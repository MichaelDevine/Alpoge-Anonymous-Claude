import Proofs.MvPolynomial.MvpolyMatrixDet128
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

noncomputable section
namespace aux_sym_7646.F.AuxNs2217
open MvPolynomial
open Matrix hiding map
variable {N : ℕ}

section
variable {A B : Type} [CommRing A] [CommRing B]
def aux_sym_378 (a : Fin N → A) : aux_sym_123 N A := ∑ j, C (a j) * X j
theorem aux_lem_6982 (i : Fin N) : (1 : Matrix (Fin N) (Fin N) A) i = Pi.single i 1 := _root_.funext fun j => by rw [one_apply, Pi.single_apply, if_congr eq_comm rfl rfl]
theorem aux_sym_6770 (a : Fin N → A) : (aux_sym_378 a).IsHomogeneous 1 := .sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ j
theorem aux_sym_4866 (a b : Fin N → A) : aux_sym_378 (a + b) = aux_sym_378 a + aux_sym_378 b := by simp [aux_sym_378, add_mul, Finset.sum_add_distrib]
theorem aux_sym_3983 (c : A) (a : Fin N → A) : aux_sym_378 (c • a) = C c * aux_sym_378 a := by simp [aux_sym_378, Finset.mul_sum, mul_assoc]
theorem aux_eq_lem_5504 (l : Fin N) : aux_sym_378 (Pi.single l (1 : A)) = X l := by simp [aux_sym_378, Pi.single_apply, apply_ite C]
theorem aux_eq_lem_11487 (φ : A →+* B) (a : Fin N → A) : map φ (aux_sym_378 a) = aux_sym_378 fun i => φ (a i) := by simp [aux_sym_378]
theorem aux_eq_lem_11430 (a : Fin N → A) (i : Fin N) : eval (Pi.single i 1) (aux_sym_378 a) = a i := by simp [aux_sym_378, Pi.single_apply]
theorem aux_eq_lem_12715 (H : Matrix (Fin N) (Fin N) A) (a : Fin N → A) : aeval (fun i => aux_sym_378 (H i)) (aux_sym_378 a) = aux_sym_378 (a ᵥ* H) := by
  simp only [aux_sym_378, map_sum, map_mul, algHom_C, algebraMap_eq, aeval_X, vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm
theorem aux_sym_7610 {a : aux_sym_123 N A} {e : ℕ} (h : a.IsHomogeneous e) (m : ℕ) (f : aux_sym_123 N A) : homogeneousComponent (e + m) (a * f) = a * homogeneousComponent m f := by
  induction f using induction_on' with
  | monomial d c =>
    rw [homogeneousComponent_of_mem (h.mul (isHomogeneous_monomial c rfl)), homogeneousComponent_of_mem (isHomogeneous_monomial c rfl)]
    simp only [add_right_inj, mul_ite, mul_zero]
  | add p q u v => rw [mul_add, map_add, map_add, mul_add, u, v]
theorem aux_sym_5060 (φ : A →+* B) (m : ℕ) (f : aux_sym_123 N A) : map φ (homogeneousComponent m f) = homogeneousComponent m (map φ f) := MvPolynomial.ext _ _ fun d => by
  simp only [coeff_map, coeff_homogeneousComponent, apply_ite φ, map_zero]
theorem aux_sym_6294 {f : aux_sym_123 N A} {m : ℕ} (h : f.IsHomogeneous m) : homogeneousComponent m f = f := (homogeneousComponent_of_mem h).trans (if_pos rfl)
theorem aux_decl_16 (g : GL (Fin N) A) {I : Ideal (aux_sym_123 N A)} {f : aux_sym_123 N A} (h : f ∈ move g I) : aeval (fun i => aux_sym_378 ((g⁻¹).val i)) f ∈ I := by
  rw [move] at h
  refine Ideal.mem_comap.1 ((Ideal.span_le (I := I.comap (aeval fun i => aux_sym_378 ((g⁻¹).val i) : aux_sym_123 N A →ₐ[A] aux_sym_123 N A))).2 ?_ h)
  rintro _ ⟨p, m, rfl⟩
  have e : (aeval fun i => aux_sym_378 ((g⁻¹).val i) : aux_sym_123 N A →ₐ[A] aux_sym_123 N A).comp (aeval fun i => aux_sym_378 (g.val i)) = AlgHom.id A _ := algHom_ext fun i => by
    rw [AlgHom.comp_apply, aeval_X, aux_eq_lem_12715, show g.val i ᵥ* (g⁻¹).val = Pi.single i 1 from (congrFun g.mul_inv i).trans (aux_lem_6982 i), aux_eq_lem_5504, AlgHom.id_apply]
  have e2 := DFunLike.congr_fun e p
  rw [AlgHom.comp_apply, AlgHom.id_apply] at e2
  rw [SetLike.mem_coe, Ideal.mem_comap, show aux_sym_4033.subst g.val p = aeval (fun i => aux_sym_378 (g.val i)) p by simp only [aux_sym_4033.subst, aux_sym_378], e2]
  exact m
end

variable {K : Type} [Field K] (O : ValuationSubring K) (I : Ideal (aux_sym_123 N K))
def aux_sym_7723 (m : ℕ) (F : aux_sym_123 N K) : Prop := ∀ l, ∃ (e : ℕ) (f : aux_sym_123 N O), f.IsHomogeneous (e + m) ∧ X l ^ e * F - map O.subtype f ∈ I
variable {O I}
theorem aux_sym_7723.aux_decl_157 {m : ℕ} {f : aux_sym_123 N O} (h : f.IsHomogeneous m) : aux_sym_7723 O I m (map O.subtype f) := fun _ => ⟨0, f, by rwa [zero_add], by simp⟩
theorem aux_sym_7723.add {m : ℕ} {F G : aux_sym_123 N K} (a : aux_sym_7723 O I m F) (b : aux_sym_7723 O I m G) : aux_sym_7723 O I m (F + G) := fun l => by
  obtain ⟨e, f, p, q⟩ := a l
  obtain ⟨e', f', p', q'⟩ := b l
  refine ⟨e + e', X l ^ e' * f + X l ^ e * f', .add (by convert (isHomogeneous_X_pow l e').mul p using 1; ring) (by convert (isHomogeneous_X_pow l e).mul p' using 1; ring), ?_⟩
  convert I.add_mem (I.mul_mem_left (X l ^ e') q) (I.mul_mem_left (X l ^ e) q') using 1
  simp only [map_add, map_mul, map_pow, map_X]
  ring
theorem aux_sym_7723.mul {m m' : ℕ} {F G : aux_sym_123 N K} (a : aux_sym_7723 O I m F) (b : aux_sym_7723 O I m' G) : aux_sym_7723 O I (m + m') (F * G) := fun l => by
  obtain ⟨e, f, p, q⟩ := a l
  obtain ⟨e', f', p', q'⟩ := b l
  refine ⟨e + e', f * f', by convert p.mul p' using 1; ring, ?_⟩
  convert I.add_mem (I.mul_mem_left (X l ^ e' * G) q) (I.mul_mem_left (map O.subtype f) q') using 1
  rw [map_mul]
  ring
theorem aux_sym_7723.C (c : O) : aux_sym_7723 O I 0 (C c.1) := (map_C O.subtype c : map O.subtype (MvPolynomial.C c : aux_sym_123 N O) = _) ▸ aux_sym_7723.aux_decl_157 (isHomogeneous_C _ c)
theorem aux_sym_7723.aux_sym_256 (m : ℕ) : aux_sym_7723 O I m 0 := by simpa using aux_sym_7723.aux_decl_157 (I := I) (isHomogeneous_zero (Fin N) O m)
theorem aux_sym_7723.comp {y : Fin N → aux_sym_123 N K} (h : ∀ i, (y i).IsHomogeneous 1 ∧ aux_sym_7723 O I 1 (y i)) (m : ℕ) (f : aux_sym_123 N O) : aux_sym_7723 O I m (homogeneousComponent m (aeval y (map O.subtype f))) := by
  let S : Submonoid (aux_sym_123 N K) := ⟨⟨{F | ∃ m, F.IsHomogeneous m ∧ aux_sym_7723 O I m F}, fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.mul c, b.mul d⟩⟩, 0, isHomogeneous_one _ _, aux_sym_7723.C 1⟩
  induction f using induction_on' with
  | monomial d c =>
    obtain ⟨k, a, b⟩ : aeval y (map O.subtype (monomial d c)) ∈ S := by
      rw [map_monomial, aeval_monomial]
      exact S.mul_mem ⟨0, isHomogeneous_C _ _, aux_sym_7723.C c⟩ (S.prod_mem fun i _ => S.pow_mem ⟨1, h i⟩ _)
    rw [homogeneousComponent_of_mem a]
    split_ifs with z
    exacts [z ▸ b, .aux_sym_256 m]
  | add p q u v => rw [map_add, map_add, map_add]; exact u.add v

theorem aux_decl_365 {π : O} (hom : ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) {f : aux_sym_123 N O} (h : f ∈ I.comap (map O.subtype) ⊔ Ideal.span {C π}) (m : ℕ) :
    ∃ j c, map O.subtype j ∈ I ∧ j.IsHomogeneous m ∧ homogeneousComponent m f = j + C π * c := by
  obtain ⟨j, a, _, b, rfl⟩ := Submodule.mem_sup.1 h
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 b
  exact ⟨_, _, by rw [aux_sym_5060]; exact hom _ a m, homogeneousComponent_isHomogeneous m j, by rw [map_add, homogeneousComponent_C_mul]⟩

theorem bound [IsDiscreteValuationRing O] {π : O} (pi : Irreducible π) (hom : ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) (aux_sym_1545 : ∀ f ∈ I, f.IsHomogeneous 1 → f = 0) {l : Fin N} {j₀ : ℕ}
    (aux_sym_7502 : ∀ (f : aux_sym_123 N O) (e j : ℕ), f.IsHomogeneous 1 → f ∉ I.comap (map O.subtype) ⊔ Ideal.span {C π} → X l ^ e * f ∈ I.comap (map O.subtype) ⊔ Ideal.span {C π ^ j} → j ≤ j₀)
    {a : Fin N → K} (h : aux_sym_7723 O I 1 (aux_sym_378 a)) (i : Fin N) : π.1 ^ j₀ * a i ∈ O := by
  haveI : Nonempty (Fin N) := ⟨i⟩
  obtain ⟨k, aux_sym_4537⟩ := Finite.exists_max fun i => O.valuation (a i)
  choose b hb using fun i => (O.valuation_le_iff _ _).1 (aux_sym_4537 i)
  by_cases z : a k ∈ O
  · exact mul_mem (pow_mem π.2 _) (hb i ▸ mul_mem (b i).2 z)
  have a0 : a k ≠ 0 := fun q => z (q ▸ zero_mem O)
  obtain ⟨c, aux_sym_4538⟩ : ∃ c : O, c.1 * a k = 1 := ⟨⟨_, (O.mem_or_inv_mem _).resolve_left z⟩, inv_mul_cancel₀ a0⟩
  obtain ⟨j, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (x := c) (fun q => by simp [q] at aux_sym_4538) pi
  obtain ⟨e, f, -, q⟩ := h l
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (aux_sym_7502 (aux_sym_378 b) e j (aux_sym_6770 b) (fun m => by
    obtain ⟨t, s, p1, p2, aux_sym_838⟩ := aux_decl_365 hom m 1
    rw [aux_sym_6294 (aux_sym_6770 b), map_injective _ O.subtype_injective ((aux_sym_1545 _ p1 (p2.map _)).trans (map_zero _).symm), zero_add] at aux_sym_838
    have := congrArg (eval (Pi.single k 1)) aux_sym_838
    rw [aux_eq_lem_11430, map_mul, eval_C, show b k = 1 from Subtype.ext ((mul_eq_right₀ a0).1 (hb k))] at this
    exact pi.not_isUnit (IsUnit.of_mul_eq_one _ this.symm))
    (Submodule.mem_sup.2 ⟨X l ^ e * aux_sym_378 b - C (u.1 * π ^ j) * f, by
      rw [Ideal.mem_comap, map_sub, map_mul, map_mul, map_pow, map_X, map_C, aux_eq_lem_11487, show (fun i => O.subtype (b i)) = (u.1 * π ^ j).1 • a from _root_.funext fun i => by
        rw [Pi.smul_apply, smul_eq_mul, ← hb i, mul_left_comm, aux_sym_4538, mul_one]; rfl, aux_sym_3983, mul_left_comm]
      exact (mul_sub _ _ _ : C (u.1 * π ^ j).1 * (_ - _) = _) ▸ I.mul_mem_left _ q,
      _, Ideal.mul_mem_right f _ (Ideal.mem_span_singleton'.2 ⟨C u.1, by rw [map_mul, map_pow]⟩), sub_add_cancel _ _⟩))
  have w : (u⁻¹.1.1 : K) * u.1.1 = 1 := congrArg Subtype.val u.inv_mul
  rw [show π.1 ^ (j + r) * a i = π.1 ^ r * (b i * u⁻¹.1.1) by
    push_cast at aux_sym_4538
    rw [← hb i]
    linear_combination (π.1 ^ r * b i * u⁻¹.1.1) * aux_sym_4538 - (π.1 ^ (j + r) * b i * a k) * w]
  exact mul_mem (pow_mem π.2 _) (mul_mem (b i).2 u⁻¹.1.2)

theorem aux_decl_210 [IsDiscreteValuationRing O] {t : K} (t0 : t ≠ 0) (h : ∀ a, aux_sym_7723 O I 1 (aux_sym_378 a) → ∀ i, t * a i ∈ O) : ∃ g : GL (Fin N) K, (∀ i j, g.val i j ∈ O) ∧ (∀ i, aux_sym_7723 O I 1 (aux_sym_378 ((g⁻¹).val i))) ∧
    ∀ a, aux_sym_7723 O I 1 (aux_sym_378 (a ᵥ* (g⁻¹).val)) → ∀ i, a i ∈ O := by
  let Λ : Submodule O (Fin N → K) := ⟨⟨⟨{a | aux_sym_7723 O I 1 (aux_sym_378 a)}, fun {x y} a b => (congrArg (aux_sym_7723 O I 1) (aux_sym_4866 x y)).mpr (aux_sym_7723.add a b)⟩, by simpa [aux_sym_378] using aux_sym_7723.aux_sym_256 1⟩,
    fun c a p => (congrArg (aux_sym_7723 O I 1) (aux_sym_3983 c.1 a)).mpr ((aux_sym_7723.C c).mul p)⟩
  have e : ∀ i, Pi.single i 1 ∈ Λ := fun i => (congrArg (aux_sym_7723 O I 1) ((aux_eq_lem_5504 i).trans (map_X O.subtype i).symm)).mpr (.aux_decl_157 (isHomogeneous_X _ i))
  haveI : Submodule.IsLattice K Λ := ⟨(Submodule.fg_span (Set.finite_range fun i => (Pi.single i t⁻¹ : Fin N → K))).of_le fun a p =>
      (Submodule.mem_span_range_iff_exists_fun O).2 ⟨fun i => ⟨_, h a p i⟩, _root_.funext fun j => by
        simpa [Finset.sum_apply, Pi.single_apply, Algebra.smul_def] using (mul_right_comm t (a j) t⁻¹).trans (by rw [mul_inv_cancel₀ t0, one_mul])⟩,
    top_unique ((Pi.basisFun K _).span_eq.ge.trans (Submodule.span_mono (Set.range_subset_iff.2 fun i => (Pi.basisFun_apply K _ i).symm ▸ e i)))⟩
  let b := Module.finBasisOfFinrankEq O Λ ((Submodule.IsLattice.finrank_of_pi K Λ).trans (Fintype.card_fin N))
  have r : ∀ a : Λ, (fun i => (b.repr a i).1) ᵥ* (of fun i => (b i).1) = a.1 := fun a => by
    rw [vecMul_eq_sum, ← congrArg Subtype.val (b.sum_repr a), Submodule.coe_sum]
    rfl
  have o : (of fun i j => (b.repr ⟨_, e i⟩ j).1) * (of fun i => (b i).1) = 1 := _root_.funext fun i => (r ⟨_, e i⟩).trans (aux_lem_6982 i).symm
  refine ⟨⟨_, _, o, mul_eq_one_comm.1 o⟩, fun i j => Subtype.prop _, fun i => (b i).2, fun a p i => ?_⟩
  have := congrArg (· ᵥ* of fun i j => (b.repr ⟨_, e i⟩ j).1) (r ⟨a ᵥ* of fun i => (b i).1, p⟩)
  simp only [vecMul_vecMul, mul_eq_one_comm.1 o, vecMul_one] at this
  exact congrFun this i ▸ Subtype.prop _

theorem aux_decl_44 {π : O} (h_step_47251 : π.1 ≠ 0) (hom : ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) {g : GL (Fin N) K} (gi : ∀ i j, g.val i j ∈ O) (aux_sym_8744 : ∀ i, aux_sym_7723 O I 1 (aux_sym_378 ((g⁻¹).val i)))
    {a : Fin N → O} (h : aux_sym_305 ((move g I).comap (map O.subtype) ⊔ Ideal.span {C π}) (aux_sym_378 a)) : aux_sym_7723 O I 1 (aux_sym_378 ((π.1⁻¹ • fun i => (a i).1) ᵥ* (g⁻¹).val)) := fun l => by
  obtain ⟨r, m⟩ : aux_sym_378 (fun j => (⟨_, gi l j⟩ : O)) ∈ (((move g I).comap (map O.subtype) ⊔ Ideal.span {C π}).colon {aux_sym_378 a}).radical :=
    sum_mem fun j _ => Ideal.mul_mem_left _ _ ((h j).imp fun e q => Submodule.mem_colon_singleton.2 q)
  obtain ⟨j, p, _, q, s⟩ := Submodule.mem_sup.1 (Submodule.mem_colon_singleton.1 m)
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 q
  have k := hom _ (aux_decl_16 g p) (r + 1)
  rw [eq_sub_of_add_eq s, smul_eq_mul] at k
  simp only [map_sub, map_mul, map_pow, aux_eq_lem_11487, aux_eq_lem_12715, map_C, algHom_C, algebraMap_eq, homogeneousComponent_C_mul] at k
  rw [show (fun j => O.subtype ⟨_, gi l j⟩) ᵥ* (g⁻¹).val = Pi.single l 1 from (congrFun g.mul_inv l).trans (aux_lem_6982 l), aux_eq_lem_5504, aux_sym_6294 ((isHomogeneous_X_pow l r).mul (aux_sym_6770 _))] at k
  obtain ⟨e, f, u, v⟩ := aux_sym_7723.comp (fun i => ⟨aux_sym_6770 _, aux_sym_8744 i⟩) (r + 1) c l
  refine ⟨e + r, f, u, ?_⟩
  have w : (C π.1⁻¹ : aux_sym_123 N K) * C (O.subtype π) = 1 := by rw [← map_mul]; exact (congrArg C (inv_mul_cancel₀ h_step_47251)).trans C_1
  convert I.add_mem (I.mul_mem_left (C π.1⁻¹ * X l ^ e) k) v using 1
  rw [smul_vecMul, aux_sym_3983, show (fun i => O.subtype (a i)) = fun i => (a i).1 from rfl]
  linear_combination (X l ^ e * homogeneousComponent (r + 1) (aeval (fun i => aux_sym_378 ((g⁻¹).val i)) (map O.subtype c))) * w

end aux_sym_7646.F.AuxNs2217
