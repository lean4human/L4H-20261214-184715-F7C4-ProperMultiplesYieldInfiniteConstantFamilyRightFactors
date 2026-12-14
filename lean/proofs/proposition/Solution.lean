import Target

private noncomputable def affine (a b : ℂ) (ha : a ≠ 0) : Equiv.Perm ℂ where
  toFun z := a * z + b
  invFun z := (z - b) / a
  left_inv z := by
    dsimp
    rw [add_sub_cancel_right, mul_comm a, mul_div_cancel_right₀ _ ha]
  right_inv z := by
    dsimp
    rw [mul_comm a, div_mul_cancel₀ _ ha, sub_add_cancel]

private theorem affine_prod {α : Type*} (a : ℂ) (ha : a ≠ 0) (offset : α → ℂ)
    (xs : List α) :
    ∃ b : ℂ, ∀ z : ℂ,
      ((xs.map fun x => affine a (offset x) ha).prod) z = a ^ xs.length * z + b := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨a * b + offset x, fun z => ?_⟩
    simp only [List.map_cons, List.prod_cons, List.length_cons, Equiv.Perm.mul_apply]
    change a * ((xs.map fun x => affine a (offset x) ha).prod) z + offset x = _
    rw [hb, pow_succ']
    ring

private theorem affine_pow_eq_one (f : Equiv.Perm ℂ) (a b : ℂ)
    (hf : ∀ z, f z = a * z + b) (ha : a ≠ 1) (k : ℕ) (hk : a ^ k = 1) :
    f ^ k = 1 := by
  let c := b / (1 - a)
  have hc : (1 - a) * c = b := by
    change (1 - a) * (b / (1 - a)) = b
    rw [mul_comm, div_mul_cancel₀ _ (sub_ne_zero.mpr ha.symm)]
  have hfix : a * c + b = c := by linear_combination -hc
  have hpow (j : ℕ) (z : ℂ) : (f ^ j) (z + c) = a ^ j * z + c := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hf, pow_succ']
      linear_combination hfix
  ext z
  have hz := hpow k (z - c)
  simpa [hk] using hz

private theorem repeat_reverse_prod {M : Type*} [Monoid M] (f : ℕ → M) (d : ℕ)
    (h : ∀ k i : ℕ, f (d * k + i) = f i) (k : ℕ) :
    ((List.range (d * k)).reverse.map f).prod = ((List.range d).reverse.map f).prod ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, List.range_add, List.reverse_append, List.map_append, List.prod_append,
      ih, pow_succ']
    congr 1
    rw [← List.map_reverse, List.map_map]
    congr 2
    funext i
    exact h k i

private theorem translation_powers {f : Equiv.Perm ℂ} (hf : ∀ z, f z = z + 1)
    (k : ℕ) : (f ^ k) 0 = (k : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hf, ih, Nat.cast_succ]

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro G inst H ψ n hn hpow hproper hmove
  dsimp only
  let X := Quotient (QuotientGroup.rightRel H)
  let state : G → X := Quotient.mk (QuotientGroup.rightRel H)
  let fword (a g : G) (i : ℕ) : FreeGroup X := FreeGroup.of (state (a * (ψ ^ i) g))
  let relators : Set (FreeGroup X) := {w | ∃ a g : G, w = ((List.range n).reverse.map (fword a g)).prod}
  change Infinite (FreeGroup X ⧸ Subgroup.normalClosure relators)
  obtain ⟨g, hg⟩ := hmove
  let x0 := state g
  let x1 := state (ψ g)
  have hne : x0 ≠ x1 := fun he => hg ((QuotientGroup.rightRel_apply).mp (Quotient.exact he))
  let d := orderOf ψ
  obtain ⟨k, hk⟩ := orderOf_dvd_iff_pow_eq_one.mpr hpow
  have hk' : n = d * k := hk
  have hnpos : 0 < n := by omega
  have hdlt : d < n := lt_of_le_of_ne (Nat.le_of_dvd hnpos ⟨k, hk'⟩) (Ne.symm hproper)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n (by omega)
  have hζnz : ζ ≠ 0 := Complex.exp_ne_zero _
  have hdpos : 0 < d := by
    by_contra! h
    have hd : d = 0 := Nat.eq_zero_of_le_zero h
    rw [hd, Nat.zero_mul] at hk'
    omega
  have hζd : ζ ^ d ≠ 1 := fun he =>
    (not_le_of_gt hdlt) (Nat.le_of_dvd hdpos ((hζ.pow_eq_one_iff_dvd d).1 he))
  let offset (x : X) : ℂ := if x = x1 then 1 else 0
  let perm (x : X) : Equiv.Perm ℂ := affine ζ (offset x) hζnz
  let eval : FreeGroup X →* Equiv.Perm ℂ := FreeGroup.lift perm
  have heval (x : X) : eval (FreeGroup.of x) = perm x := by simp [eval]
  have kills : Subgroup.normalClosure relators ≤ eval.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro w ⟨a, b, rfl⟩
    apply MonoidHom.mem_ker.mpr
    have hperiod (j i : ℕ) : fword a b (d*j+i) = fword a b i := by
      change FreeGroup.of (state (a * (ψ ^ (d*j+i)) b)) = _
      simp only [pow_add, pow_mul, d, pow_orderOf_eq_one, one_pow, one_mul]
      rfl
    rw [hk', repeat_reverse_prod (fword a b) d hperiod k, map_pow]
    let images := ((List.range d).reverse.map fun i => state (a * (ψ ^ i) b))
    have hmap : eval ((List.range d).reverse.map (fword a b)).prod =
        (images.map fun x => affine ζ (offset x) hζnz).prod := by
      rw [map_list_prod, List.map_map]
      simp only [images, List.map_map, Function.comp_def, fword, heval, perm]
    rw [hmap]
    obtain ⟨c, hc⟩ := affine_prod ζ hζnz offset images
    have hlen : images.length = d := by simp [images]
    rw [hlen] at hc
    exact affine_pow_eq_one _ (ζ^d) c hc hζd k (by rw [← pow_mul, ← hk']; exact hζ.pow_eq_one)
  let N := Subgroup.normalClosure relators
  let lift : FreeGroup X ⧸ N →* Equiv.Perm ℂ := QuotientGroup.lift N eval kills
  let z : FreeGroup X ⧸ N := QuotientGroup.mk (FreeGroup.of x1 * (FreeGroup.of x0)⁻¹)
  have hz (w : ℂ) : lift z w = w + 1 := by
    change (QuotientGroup.lift N eval kills) (QuotientGroup.mk _) w = _
    rw [QuotientGroup.lift_mk', map_mul, map_inv, heval, heval, Equiv.Perm.mul_apply]
    simp [perm, offset, hne, affine, div_mul_cancel₀ _ hζnz, mul_comm ζ]
  refine Infinite.of_injective (fun j : ℕ => z ^ j) ?_
  intro i j hij
  have h := congrArg (fun a : FreeGroup X ⧸ N => lift a 0) hij
  simp only [map_pow, translation_powers hz] at h
  exact_mod_cast h
