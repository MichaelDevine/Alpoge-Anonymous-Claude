import Mathlib

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace aux_sym_6671.aux_sym_4354
open Matrix Polynomial

variable {ι R k : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field k]
theorem det_eq_lem_16 (ν : ι → ℚ) {M : Matrix ι ι R} (h : ∀ a b, a ≠ b → ν a ≤ ν b → M a b = 0) : M.det = ∏ a, M a a := by
  rw [det_apply, Finset.sum_eq_single 1]
  · simp
  · intro σ _ hσ
    obtain ⟨a, ha, hν⟩ : ∃ a, σ a ≠ a ∧ ν (σ a) ≤ ν a := by
      by_contra! c
      obtain ⟨b, hb⟩ : ∃ b, σ b ≠ b := by by_contra! e; exact hσ (Equiv.ext e)
      have : ∑ a, ν a < ∑ a, ν (σ a) := Finset.sum_lt_sum
        (fun a _ => (eq_or_ne (σ a) a).elim (fun e => by rw [e]) fun e => (c a e).le) ⟨b, Finset.mem_univ _, c b hb⟩
      exact this.ne (Equiv.sum_comp σ ν).symm
    rw [Finset.prod_eq_zero (f := fun i => M (σ i) i) (Finset.mem_univ a) (h _ _ ha hν), smul_zero]
  · simp
theorem aux_eq_lem_724 {S : Type} [CommRing S] (φ : R →+* S) (g : Matrix ι ι R) (y : ι → R) : φ ∘ (g *ᵥ y) = g.map φ *ᵥ (φ ∘ y) :=
  funext fun i => φ.map_mulVec g y i
theorem aux_sym_110 [IsDomain R] (e₀ e₁ : R →+* k) (hu : ∀ r, e₀ r ≠ 0 → e₁ r ≠ 0 → IsUnit r) (A : (ι → R) → Matrix ι ι R)
    (A₀ : (ι → k) → Matrix ι ι k) (h₀ : ∀ x, (A x).map e₀ = A₀ (e₀ ∘ x)) (h₁ : ∀ x, (A x).map e₁ = A₀ (e₁ ∘ x)) (ν : ι → ℚ)
    (up : ∀ x, (∀ i, ν i < 0 → x i = 0) → ∀ a b, a ≠ b → ν a ≤ ν b → A x a b = 0)
    (aux_sym_9054 : ∀ x, (∀ i, 0 < ν i → x i = 0) → ∀ a b, a ≠ b → ν b ≤ ν a → A x a b = 0)
    {η : Matrix ι ι R} (u : IsUnit η) (hm : ∀ x, η * A x = A (η *ᵥ x) * η) (z0 : η.map e₀ = 1)
    (hg : ∀ a b, ν a ≠ ν b → e₁ (η a b) = 0) (i : ι) (hi : ν i = 0) (b : ι) :
    A₀ (η.map e₁ *ᵥ Pi.single i 1) b b = A₀ (Pi.single i 1) b b := by
  let M : Matrix ι ι R := of fun a c => if 0 < ν a then η a c else (1 : Matrix ι ι R) a c
  have m0 : M.map e₀ = 1 := by
    ext a c
    have := congrFun (congrFun z0 a) c
    simp only [M, map_apply, of_apply, one_apply] at this ⊢
    split_ifs at this ⊢ <;> simp [this]
  have mv : ∀ {S : Type} [CommRing S] (φ : R →+* S) (x : ι → S) (a), (M.map φ *ᵥ x) a = if 0 < ν a then (η.map φ *ᵥ x) a else x a :=
    fun φ x a => by
      split_ifs with p
      · simp [M, mulVec, dotProduct, p]
      · simp [M, mulVec, dotProduct, p, one_apply, apply_ite φ]
  have u1 : (η.map e₁).det ≠ 0 := ((isUnit_iff_isUnit_det _).1 (u.map e₁.mapMatrix)).ne_zero
  have m1 : (M.map e₁).det ≠ 0 := fun z => by
    obtain ⟨x, x0, hx⟩ := exists_mulVec_eq_zero_iff.2 z
    have f : ∀ a, ¬ 0 < ν a → x a = 0 := fun a p => by simpa [mv, p] using congrFun hx a
    refine x0 (eq_zero_of_mulVec_eq_zero u1 (funext fun a => ?_))
    by_cases p : 0 < ν a
    · simpa [mv, p] using congrFun hx a
    · refine Finset.sum_eq_zero fun c _ => ?_
      by_cases q : 0 < ν c
      · simp [hg a c fun e => p (e ▸ q)]
      · simp [f c q]
  have aux_sym_2578 : IsUnit M.det := hu _ (by rw [e₀.map_det]; simp [m0]) (by rw [e₁.map_det]; exact m1)
  obtain ⟨x, hx⟩ : ∃ x, M *ᵥ x = Pi.single i 1 := ⟨M⁻¹ *ᵥ _, by rw [mulVec_mulVec, mul_nonsing_inv _ aux_sym_2578, one_mulVec]⟩
  have sg : ∀ e : R →+* k, e ∘ Pi.single i 1 = (Pi.single i 1 : ι → k) := fun e => funext fun a => by
    simp [Pi.single_apply, apply_ite e]
  have x0 : e₀ ∘ x = Pi.single i 1 := by rw [← sg e₀, ← hx, aux_eq_lem_724, m0, one_mulVec]
  have x1 : e₁ ∘ x = Pi.single i 1 := sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero m1 (by
    rw [mulVec_sub, ← aux_eq_lem_724, hx, sg, sub_eq_zero]
    funext a
    rw [mv]
    split_ifs with p
    · have : a ≠ i := fun e => by simp [e, hi] at p
      simp [this, hg a i (by rw [hi]; exact p.ne')]
    · rfl))
  have hx' : ∀ a, (Pi.single i 1 : ι → R) a = if 0 < ν a then (η *ᵥ x) a else x a := fun a => hx ▸ mv (RingHom.id R) x a
  have ne : ∀ a, ν a ≠ 0 → (Pi.single i 1 : ι → R) a = 0 := fun a p => Pi.single_eq_of_ne (fun e => p (by rw [e, hi])) _
  set r := A (η *ᵥ x) b b with hr
  have d1 : (r • (1 : Matrix ι ι R) - A (η *ᵥ x)).det = 0 := by
    rw [det_eq_lem_16 (-ν) fun a c p q => by
      simp [p, aux_sym_9054 _ (fun j s => by rw [← ne j s.ne', hx', if_pos s]) a c p (neg_le_neg_iff.1 q)]]
    exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp [hr])
  have d2 : η.det * (r • (1 : Matrix ι ι R) - A x).det = 0 := by
    rw [← det_mul, mul_sub, hm, mul_smul_comm, mul_one, ← one_mul η, ← smul_mul_assoc, one_mul η, ← sub_mul, det_mul, d1, zero_mul]
  rw [((isUnit_iff_isUnit_det _).1 u).mul_right_eq_zero, det_eq_lem_16 ν fun a c p q => by
      simp [p, up _ (fun j s => by rw [← ne j s.ne, hx', if_neg s.not_gt]) a c p q], Finset.prod_eq_zero_iff] at d2
  obtain ⟨a, -, ha⟩ := d2
  have ha : r = A x a a := by simpa [sub_eq_zero] using ha
  have p0 := congrFun (congrFun (h₀ (η *ᵥ x)) b) b
  have p1 := congrFun (congrFun (h₁ (η *ᵥ x)) b) b
  have q0 := congrFun (congrFun (h₀ x) a) a
  have aux_sym_1323 := congrFun (congrFun (h₁ x) a) a
  rw [map_apply, ← hr, aux_eq_lem_724, ha] at p0 p1
  rw [x0, z0, one_mulVec] at p0
  rw [x1] at p1 aux_sym_1323
  rw [x0] at q0
  exact p1.symm.trans (aux_sym_1323.trans (q0.symm.trans p0))

variable (k) in
def aux_sym_7370 : Submonoid k[X] := ⟨⟨{f | f.eval 0 ≠ 0 ∧ f.eval 1 ≠ 0}, fun a b => by simp [a.1, a.2, b.1, b.2]⟩, by simp⟩
variable (k) in
abbrev aux_sym_7689 := Localization (aux_sym_7370 k)
instance : IsDomain (aux_sym_7689 k) := IsLocalization.isDomain_localization fun f h =>
  mem_nonZeroDivisors_of_ne_zero fun e => h.1 (by simp [e])
variable (k) in
def aux_sym_390 : aux_sym_7689 k →ₐ[k] k := IsLocalization.liftAlgHom (M := aux_sym_7370 k) (f := aeval 0) fun y => by simpa [coeff_zero_eq_eval_zero] using y.2.1
variable (k) in
def aux_decl_150 : aux_sym_7689 k →ₐ[k] k := IsLocalization.liftAlgHom (M := aux_sym_7370 k) (f := aeval 1) fun y => by simpa using y.2.2
theorem alg_hom_eval_eq_of_poly_lem_2 (f : k[X]) : aux_sym_390 k (algebraMap _ _ f) = f.eval 0 := by simp [aux_sym_390, coeff_zero_eq_eval_zero]
theorem alg_hom_eval_eq_of_poly_lem (f : k[X]) : aux_decl_150 k (algebraMap _ _ f) = f.eval 1 := by simp [aux_decl_150]
theorem aux_lem_20379 (r : aux_sym_7689 k) (a : aux_sym_390 k r ≠ 0) (b : aux_decl_150 k r ≠ 0) : IsUnit r := by
  obtain ⟨⟨f, s⟩, h⟩ := IsLocalization.surj (aux_sym_7370 k) r
  have us := IsLocalization.map_units (aux_sym_7689 k) s
  have : f ∈ aux_sym_7370 k := ⟨by rw [← alg_hom_eval_eq_of_poly_lem_2, ← h, map_mul]; exact mul_ne_zero a (us.map _).ne_zero,
    by rw [← alg_hom_eval_eq_of_poly_lem, ← h, map_mul]; exact mul_ne_zero b (us.map _).ne_zero⟩
  exact isUnit_of_mul_isUnit_left (h ▸ IsLocalization.map_units (aux_sym_7689 k) ⟨f, this⟩)

variable (c : ι → Matrix ι ι ℤ)
def aux_sym_2498 (R : Type) [CommRing R] (x : ι → R) : Matrix ι ι R := ∑ i, x i • (c i).map (Int.cast : ℤ → R)
def matrixLinearMapDef_3 (R : Type) [CommRing R] : (ι → R) →ₗ[R] Matrix ι ι R := Fintype.linearCombination R fun i => (c i).map (Int.cast : ℤ → R)
variable {c}
theorem aux_eq_lem_6648 (x : ι → R) : aux_sym_2498 c R x = matrixLinearMapDef_3 c R x := rfl
theorem aux_eq_lem_10227 {S : Type} [CommRing S] (φ : R →+* S) (x : ι → R) : (aux_sym_2498 c R x).map φ = aux_sym_2498 c S (φ ∘ x) := by
  ext; simp [aux_sym_2498, Matrix.sum_apply]
variable (c k) in
def AuxNs4271 : Submonoid (Matrix ι ι k) where
  carrier := {g | ∃ η : Matrix ι ι (aux_sym_7689 k), IsUnit η ∧ (∀ x, η * aux_sym_2498 c _ x = aux_sym_2498 c _ (η *ᵥ x) * η) ∧ η.map (aux_sym_390 k) = 1 ∧ η.map (aux_decl_150 k) = g}
  one_mem' := ⟨1, isUnit_one, by simp, by simp, by simp⟩
  mul_mem' := fun ⟨η, a, b, d, e⟩ ⟨η', a', b', d', e'⟩ => ⟨η * η', a.mul a', fun x => by
    rw [mul_assoc, b', ← mul_assoc, b, mulVec_mulVec, mul_assoc], by rw [Matrix.map_mul, d, d', one_mul],
    by rw [Matrix.map_mul, e, e']⟩
theorem aux_sym_4295 (inj : ∀ x, aux_sym_2498 c k x = 0 → x = 0) {P P' g : Matrix ι ι k} (e : P * P' = 1) (ν : ι → ℚ)
    (aux_sym_8744 : ∀ i a b, (P' * aux_sym_2498 c k (Pᵀ i) * P) a b ≠ 0 → ν a = ν i + ν b ∧ (ν i = 0 → a = b)) (h : g ∈ AuxNs4271 k c)
    (hg : ∀ a b, ν a ≠ ν b → (P' * g * P) a b = 0) (i : ι) (hi : ν i = 0) : g *ᵥ Pᵀ i = Pᵀ i := by
  obtain ⟨η, u, hm, z0, aux_sym_7014⟩ := h
  have e' := mul_eq_one_comm.1 e
  let A : ∀ {S : Type} [CommRing S] (φ : k →+* S) (x : ι → S), Matrix ι ι S := fun φ x => P'.map φ * aux_sym_2498 c _ (P.map φ *ᵥ x) * P.map φ
  have hA : ∀ {S : Type} [CommRing S] (φ : k →+* S) (x : ι → S) a b, A φ x a b = ∑ j, x j * φ ((P' * aux_sym_2498 c k (Pᵀ j) * P) a b) :=
    fun φ x a b => by
      have : P.map φ *ᵥ x = ∑ j, x j • φ ∘ Pᵀ j := by ext; simp [mulVec, dotProduct, mul_comm]
      simp only [A, this, aux_eq_lem_6648, map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply, mul_smul_comm, smul_mul_assoc,
        Matrix.smul_apply, smul_eq_mul]
      simp only [← aux_eq_lem_6648, ← aux_eq_lem_10227, ← Matrix.map_mul, map_apply]
  have z : ∀ {S : Type} [CommRing S] (φ : k →+* S) (x : ι → S) a b, a ≠ b → (∀ j, ν j ≠ 0 → ν a = ν j + ν b → x j = 0) → A φ x a b = 0 :=
    fun φ x a b p q => (hA φ x a b).trans (Finset.sum_eq_zero fun j _ => by
      by_cases t : (P' * aux_sym_2498 c k (Pᵀ j) * P) a b = 0
      · rw [t, map_zero, mul_zero]
      · rw [q j (fun s => p ((aux_sym_8744 j a b t).2 s)) (aux_sym_8744 j a b t).1, zero_mul])
  let ι₀ := algebraMap k (aux_sym_7689 k)
  have cm : ∀ (f : aux_sym_7689 k →ₐ[k] k) (M : Matrix ι ι k), (M.map ι₀).map f = M := fun f M => by ext; simp [ι₀]
  have sp : ∀ (f : aux_sym_7689 k →ₐ[k] k) x, (A ι₀ x).map f.toRingHom = A (RingHom.id k) (f.toRingHom ∘ x) := fun f x => by
    ext a b; simp [hA, ι₀]
  have aux_sym_2758 : P.map ι₀ * P'.map ι₀ = 1 := by rw [← Matrix.map_mul, e]; simp
  have m1 : (P'.map ι₀ * η * P.map ι₀).map (aux_decl_150 k).toRingHom = P' * g * P := by
    rw [Matrix.map_mul, Matrix.map_mul]; exact congrArg₂ _ (congrArg₂ _ (cm _ _) aux_sym_7014) (cm _ _)
  have K := aux_sym_110 (aux_sym_390 k).toRingHom (aux_decl_150 k).toRingHom aux_lem_20379 (A ι₀) (A (RingHom.id k)) (sp _) (sp _) ν
    (fun x p a b q s => z _ x a b q fun j t w => p j (lt_of_le_of_ne (by linarith) t))
    (fun x p a b q s => z _ x a b q fun j t w => p j (lt_of_le_of_ne (by linarith) t.symm))
    (η := P'.map ι₀ * η * P.map ι₀) (((IsUnit.of_mul_eq_one_right _ aux_sym_2758).mul u).mul (.of_mul_eq_one _ aux_sym_2758)) (fun x => by
      simp only [A, mulVec_mulVec, ← mul_assoc, aux_sym_2758, one_mul]
      simp only [mul_assoc, ← mul_assoc (P.map ι₀), aux_sym_2758, one_mul]
      rw [← mul_assoc η, hm, mulVec_mulVec, mul_assoc])
    (by rw [Matrix.map_mul, Matrix.map_mul]
        exact (congrArg₂ _ (congrArg₂ _ (cm _ _) z0) (cm _ _)).trans (by rw [mul_one, e']))
    (fun a b p => (congrFun (congrFun m1 a) b).trans (hg a b p)) i hi
  rw [m1] at K
  have K : A (RingHom.id k) ((P' * g * P) *ᵥ Pi.single i 1) = A (RingHom.id k) (Pi.single i 1) := by
    ext a b
    rcases eq_or_ne a b with rfl | p
    · exact K a
    · rw [z _ _ a b p fun j t _ => by simpa using hg j i (hi ▸ t), z _ _ a b p fun j t _ => Pi.single_eq_of_ne (fun s => t (by rw [s, hi])) _]
  have K := congrArg (P * · * P') K
  simp only [A, RingHom.coe_id, Matrix.map_id, mulVec_mulVec, ← mul_assoc, e, one_mul] at K
  simp only [mul_assoc, e, mul_one, ← mulVec_mulVec, mulVec_single_one] at K
  exact sub_eq_zero.1 (inj _ (by rw [aux_eq_lem_6648, map_sub]; exact sub_eq_zero.2 K))

end aux_sym_6671.aux_sym_4354
