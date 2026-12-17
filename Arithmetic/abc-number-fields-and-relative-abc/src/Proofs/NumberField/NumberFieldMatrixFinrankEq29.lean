import Proofs.NumberField.NumberFieldMatrixFinrank42

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module aux_sym_349

variable {n ι κ μ : Type} [Fintype n] [DecidableEq n]

theorem eq_of_matrix_lem_702 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (b : Basis n R S)
    (t : Matrix κ ι ℤ) :
    aux_decl_46 b (aux_sym_9362 S t) = aux_sym_9362 R (matrixDef_199 n t) := by
  ext k i
  simp only [aux_decl_46, matrixDef_199, aux_sym_9362, Matrix.of_apply, Matrix.map_apply, map_intCast]
  rw [← Matrix.diagonal_intCast', Matrix.diagonal_apply]
  split_ifs <;> simp

theorem eq_of_matrix_lem_824 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype κ]
    (b : Basis n R S)
    (t : Matrix μ κ S) (s : Matrix κ ι S) : aux_decl_46 b (t * s) = aux_decl_46 b t * aux_decl_46 b s := by
  ext k i
  simp only [aux_decl_46, Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul, Matrix.sum_apply,
    Fintype.sum_prod_type]

theorem eq_of_matrix_lem_195 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (b : Basis n R S)
    (t t' : Matrix κ ι S) :
    aux_decl_46 b (t + t') = aux_decl_46 b t + aux_decl_46 b t' := by
  ext k i
  simp [aux_decl_46]

omit [Fintype n] in
theorem aux_eq_lem_13540 (f : κ → ι) : matrixDef_199 n (aux_sym_10991 ℤ f) = aux_sym_10991 ℤ (Prod.map f (id : n → n)) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrixDef_199, aux_sym_10991, Matrix.of_apply, Prod.map, id, Prod.ext_iff]
  by_cases h : c = a <;> by_cases h' : i = f k <;> simp [h, h', eq_comm]

omit [Fintype n] in
theorem matrix_lem_101 [DecidableEq ι] (q : ℤ) : matrixDef_199 n (q • (1 : Matrix ι ι ℤ)) =
    q • (1 : Matrix (ι × n) (ι × n) ℤ) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrixDef_199, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h : a = c <;> by_cases h' : k = i <;> simp [h, h']

private theorem eq_of_number_field_finrank_lem_5 {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (b_eq : ∀ j, b j = ω j) (y : 𝓞 𝔽) (i : Fin (finrank ℚ 𝔽)) :
    b.repr (y : 𝔽) i = (ω.repr y i : ℚ) := by
  have hy : (y : 𝔽) = b.equivFun.symm (fun j => (ω.repr y j : ℚ)) := by
    rw [Basis.equivFun_symm_apply]
    conv_lhs => rw [← ω.sum_repr y]
    change algebraMap (𝓞 𝔽) 𝔽 _ = _
    simp [map_sum, b_eq, Int.cast_smul_eq_zsmul]
  rw [hy, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

theorem eq_of_matrix_lem_38 {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (b_eq : ∀ j, b j = ω j) (t : Matrix κ ι (𝓞 𝔽)) :
    aux_decl_46 b (aux_sym_137 t) = aux_sym_9362 ℚ (aux_decl_46 ω t) := by
  ext k i
  simp only [aux_decl_46, aux_sym_137, aux_sym_9362, Matrix.of_apply, Matrix.map_apply,
      Algebra.leftMulMatrix_eq_repr_mul, b_eq]
  rw [← eq_of_number_field_finrank_lem_5 b_eq]
  rfl

end aux_sym_5167.aux_sym_10058

end

end

section

open scoped BigOperators ENNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module aux_sym_349

section h_step_35990
variable {n ι κ : Type} [Fintype n] [DecidableEq n]

private theorem aux_eq_lem_12290 {𝔽 : Type} [Field 𝔽] [Algebra ℚ 𝔽] (b : Basis n ℚ 𝔽) (f : κ → ι) :
    aux_decl_46 b (aux_sym_10991 𝔽 f) = aux_sym_10991 ℚ (Prod.map f (id : n → n)) := by
  ext k i
  by_cases h1 : i.1 = f k.1 <;> by_cases h2 : k.2 = i.2 <;>
    simp [aux_decl_46, aux_sym_10991, Matrix.one_apply, Prod.ext_iff, h1, h2, eq_comm]

end h_step_35990

namespace AuxNs1018
variable {T T' : aux_sym_223} {n : Type} [Fintype n] [DecidableEq n] (h : AuxNs1018 T T' n) {ι κ : Type}
  [Fintype ι] [Fintype κ]

theorem aux_iff_lem_1887 (S : T'.Sub ι) : T'.AuxNs94 S ↔ T.AuxNs94 (h.e ι S) := by
  unfold aux_sym_223.AuxNs94
  rw [← h.mem, ← h.o ι, (h.e ι).le_iff_le]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun t => imp_congr_right fun _ => ?_))
  rw [← h.aux_sym_9569, ← h.aux_sym_9569, ← (h.e ι).map_inf, (h.e ι).injective.eq_iff]

theorem card_eq_lem_111 (S : T'.Sub ι) : T.aux_sym_332 (h.e ι S) = Fintype.card n * T'.aux_sym_332 S := by
  unfold aux_sym_223.aux_sym_332
  rw [← h.o ι, ← h.aux_sym_9569, ← h.rel, ENNReal.toReal_mul, ENNReal.toReal_natCast]

include h in
theorem aux_lem_13515 {ℓ : ℕ} (hT : T.AuxNs4 ℓ) : T'.AuxNs4 ℓ := by
  intro ι _ _ S hS q hq
  apply (h.e ι).injective
  rw [h.map, matrix_lem_101, h.aux_sym_9569]
  exact hT _ ((h.mem S).1 hS) q hq

theorem aux_lem_7366 (S : T'.Sub ι) (S' : T'.Sub κ) :
    h.e (ι ⊕ κ) (S.aux_sym_6126 S') = (h.e ι S).aux_sym_254 (aux_sym_10991 ℤ (Prod.map Sum.inl (id : n → n))) ⊓
      (h.e κ S').aux_sym_254 (aux_sym_10991 ℤ (Prod.map Sum.inr (id : n → n))) := by
  rw [AuxStruct26.Sub.aux_eq_lem_12568, (h.e _).map_inf, h.comap, h.comap, aux_eq_lem_13540, aux_eq_lem_13540]

theorem aux_eq_lem_11988 : h.e Unit T'.o = T.o.pow (Unit × n) := by
  simpa only [AuxStruct26.Sub.aux_eq_lem_16223] using h.o Unit

end AuxNs1018

namespace AuxNs4089
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽}
  {M : aux_sym_3844.{0} ℚ}
  {N : aux_sym_3844.{0} 𝔽} (st : AuxNs4089 b M N) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem aux_lem_7366 (S : N.Sub ι) (S' : N.Sub κ) :
    st.e (ι ⊕ κ) (S.aux_sym_6126 S') = (st.e ι S).aux_sym_254 (aux_sym_10991 ℚ (Prod.map Sum.inl (id : n → n))) ⊓
      (st.e κ S').aux_sym_254 (aux_sym_10991 ℚ (Prod.map Sum.inr (id : n → n))) := by
  rw [AuxStruct26.Sub.aux_eq_lem_12568, map_inf, st.comap, st.comap, aux_eq_lem_12290, aux_eq_lem_12290]

theorem eq_of_matrix_lem_706 (t : Matrix κ ι ℤ) (S : N.Sub ι) :
    st.e κ (S.map (aux_sym_9362 𝔽 t)) = (st.e ι S).map (aux_sym_9362 ℚ (matrixDef_199 n t)) := by
  rw [st.map, eq_of_matrix_lem_702]

theorem eq_of_matrix_lem_930 (t : Matrix κ ι ℤ) (S : N.Sub κ) :
    st.e ι (S.aux_sym_254 (aux_sym_9362 𝔽 t)) = (st.e κ S).aux_sym_254 (aux_sym_9362 ℚ (matrixDef_199 n t)) := by
  rw [st.comap, eq_of_matrix_lem_702]

end AuxNs4089

theorem matrix_eq_lem_203 {K : Type} [Field K] {M : aux_sym_3844.{0} K} {ι : Type} [Fintype ι]
    [DecidableEq ι] {a : K}
    (ha : a ≠ 0) (S : M.Sub ι) : S.map (a • (1 : Matrix ι ι K)) = S := by
  apply Subtype.ext
  rw [AuxStruct26.Sub.eq_of_matrix_lem_4, eq_of_matrix_lem_88, aux_eq_lem_2299, Submodule.map_smul _ _ _ ha, Submodule.map_id]

end aux_sym_5167.aux_sym_10058

end

end

section

open scoped BigOperators ENNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module aux_sym_349

variable {A : aux_sym_279} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : AuxNs3692 A.toAuxStruct53 𝔽 ω) (ℓ : Nat.Primes) {T' : aux_sym_223}
  (h : AuxNs1018 (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽))) {ι κ : Type} [Fintype ι] [Fintype κ]

def AuxNs3692.auxDef_5041 (ι : Type) [Fintype ι] : E.B.M.Sub ι →o T'.Sub ι where
  toFun S := (h.e ι).symm (A.aux_sym_2528 ℓ (E.st.e ι S))
  monotone' _ _ hS := (h.e ι).symm.monotone ((A.aux_sym_2528 ℓ).monotone (OrderHomClass.mono (E.st.e ι) hS))

namespace AuxNs3692

@[simp] theorem aux_eq_lem_7506 (S : E.B.M.Sub ι) : h.e ι (E.auxDef_5041 ℓ h ι S) = A.aux_sym_2528 ℓ (E.st.e ι S) :=
  (h.e ι).apply_symm_apply _

theorem aux_lem_22409 (S : E.B.M.Sub ι) : T'.AuxNs94 (E.auxDef_5041 ℓ h ι S) ∧ T'.aux_sym_332 (E.auxDef_5041 ℓ h ι S) =
    aux_sym_3844.aux_sym_6360 S := by
  refine ⟨(h.aux_iff_lem_1887 _).2 (by rw [aux_eq_lem_7506]; exact (A.fld_288 ℓ _).1), ?_⟩
  have key := h.card_eq_lem_111 (E.auxDef_5041 ℓ h ι S)
  rw [aux_eq_lem_7506, (A.fld_288 ℓ _).2, E.st.aux_sym_6360] at key
  have hd : (Fintype.card (Fin (finrank ℚ 𝔽)) : ℝ) ≠ 0 := by
    rw [Fintype.card_fin]
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  exact (mul_left_cancel₀ hd key).symm

theorem aux_eq_lem_11067 (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.auxDef_5041 ℓ h (ι ⊕ κ) (S.aux_sym_6126 S') = (E.auxDef_5041 ℓ h ι S).aux_sym_6126 (E.auxDef_5041 ℓ h κ S') := by
  apply (h.e (ι ⊕ κ)).injective
  rw [h.aux_lem_7366, aux_eq_lem_7506, aux_eq_lem_7506, aux_eq_lem_7506, E.st.aux_lem_7366, ← top_inf_eq ((E.st.e ι S).aux_sym_254 _),
    ← AuxNs5586.aux_sym_4279 (R := ℚ), ← AuxNs5586.aux_sym_4279 (R := ℚ), A.aux_sym_4424, A.aux_sym_4424,
    show A.aux_sym_2528 ℓ ⊤ = _ from (A.aux_sym_6286 ℓ).aux_eq_lem_9487 A.mass, inf_assoc]
  refine inf_eq_right.2 ?_
  rw [AuxStruct26.Sub.aux_iff_lem_16]
  intro x hx
  have h1 := (AuxStruct26.Sub.aux_iff_lem_777.1 hx.1)
  have h2 := (AuxStruct26.Sub.aux_iff_lem_777.1 hx.2)
  rw [AuxStruct26.Sub.aux_lem_614]
  rintro ⟨j | j, m⟩
  · exact AuxStruct26.Sub.aux_lem_614.1 ((A.fld_288 ℓ (E.st.e ι S)).1.2.1 h1) (j, m)
  · exact AuxStruct26.Sub.aux_lem_614.1 ((A.fld_288 ℓ (E.st.e κ S')).1.2.1 h2) (j, m)

theorem of_matrix_lem_126 (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.auxDef_5041 ℓ h ι (S ⊓ S'.aux_sym_254 (aux_sym_9362 𝔽 t)) =
        E.auxDef_5041 ℓ h ι S ⊓ (E.auxDef_5041 ℓ h κ S').aux_sym_254 t := by
  apply (h.e ι).injective
  rw [aux_eq_lem_7506, map_inf, E.st.eq_of_matrix_lem_930, A.aux_sym_4424, map_inf, h.comap, aux_eq_lem_7506, aux_eq_lem_7506]

theorem aux_lem_30749 (a : T'.AuxStruct247 (aux_sym_4202 aux_sym_247))
    (ha : ∀ g ι [Fintype ι] (S : T'.Sub ι), h.e ι (a.app g S) = (A.aux_sym_2198 ℓ).app g (h.e ι S))
    (g : aux_sym_4202 aux_sym_247) (ι : Type)
    [Fintype ι] (S : E.B.M.Sub ι) : a.app g (E.auxDef_5041 ℓ h ι S) =
        E.auxDef_5041 ℓ h ι ((E.B.act.hom g).app ι S) := by
  apply (h.e ι).injective
  rw [ha, aux_eq_lem_7506, aux_eq_lem_7506, A.fld_1185, E.act]

theorem finrank_ennreal_of_matrix_lem_2 (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι) :
    (finrank ℚ 𝔽 : ℝ≥0∞) * T'.rel (E.auxDef_5041 ℓ h κ (S.map (aux_sym_9362 𝔽 t)))
        ((E.auxDef_5041 ℓ h ι S).map t) =
      A.matrixEnnrealNnrealDef_2 ℓ (matrixDef_199 (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S) := by
  have key := h.rel (E.auxDef_5041 ℓ h κ (S.map (aux_sym_9362 𝔽 t))) ((E.auxDef_5041 ℓ h ι S).map t)
  rw [Fintype.card_fin, aux_eq_lem_7506, h.map, aux_eq_lem_7506, E.st.eq_of_matrix_lem_706] at key
  exact key

end AuxNs3692
end aux_sym_5167.aux_sym_10058

end

end

section

open scoped BigOperators ENNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module aux_sym_349

namespace AuxNs1018
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {T T' : aux_sym_223} (h : AuxNs1018 T T' (Fin (finrank ℚ 𝔽)))
  (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def matrixDef_42 (t : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) : T'.Sub κ :=
  (h.e κ).symm ((h.e ι X).map (aux_decl_46 ω t))

theorem of_matrix_lem_36 (t : Matrix κ ι ℤ) (X : T'.Sub ι) : h.matrixDef_42 ω (aux_sym_9362 (𝓞 𝔽) t) X =
    X.map t := by
  have hc : aux_sym_9362 ℤ (matrixDef_199 (Fin (finrank ℚ 𝔽)) t) = matrixDef_199 (Fin (finrank ℚ 𝔽)) t := by
    ext k i
    simp
  rw [matrixDef_42, eq_of_matrix_lem_702, hc, ← h.map, OrderIso.symm_apply_apply]

theorem eq_of_matrix_lem_785 (t : Matrix μ κ (𝓞 𝔽)) (s : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) :
    h.matrixDef_42 ω (t * s) X = h.matrixDef_42 ω t (h.matrixDef_42 ω s X) := by
  rw [matrixDef_42, matrixDef_42, matrixDef_42, OrderIso.apply_symm_apply, AuxStruct26.Sub.aux_eq_lem_195, eq_of_matrix_lem_824]

theorem eq_of_matrix_lem_868 (t : Matrix κ ι (𝓞 𝔽)) (X X' : T'.Sub ι) :
    h.matrixDef_42 ω t (X ⊔ X') = h.matrixDef_42 ω t X ⊔ h.matrixDef_42 ω t X' := by
  rw [matrixDef_42, matrixDef_42, matrixDef_42, (h.e ι).map_sup, AuxStruct26.Sub.of_matrix_lem_4, (h.e κ).symm.map_sup]

theorem le_of_matrix_lem_14 (t t' : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) :
    h.matrixDef_42 ω (t + t') X ≤ h.matrixDef_42 ω t X ⊔ h.matrixDef_42 ω t' X := by
  rw [matrixDef_42, matrixDef_42, matrixDef_42, ← (h.e κ).symm.map_sup, (h.e κ).symm.le_iff_le, eq_of_matrix_lem_195]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := AuxStruct26.Sub.aux_sym_206.1 hy
  let _ : Module ℤ T.W := T.mod
  rw [aux_eq_lem_4112]
  exact add_mem (AuxStruct26.Sub.aux_iff_lem_16.1 le_sup_left (AuxStruct26.Sub.aux_sym_206.2 ⟨x, hx, rfl⟩))
    (AuxStruct26.Sub.aux_iff_lem_16.1 le_sup_right (AuxStruct26.Sub.aux_sym_206.2 ⟨x, hx, rfl⟩))

end AuxNs1018

namespace AuxNs3692
variable {A : aux_sym_279} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : AuxNs3692 A.toAuxStruct53 𝔽 ω) (ℓ : Nat.Primes) {T' : aux_sym_223}
  (h : AuxNs1018 (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽))) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem le_of_matrix_lem_20 (t : Matrix κ ι (𝓞 𝔽)) (S : E.B.M.Sub ι) :
    h.matrixDef_42 ω t (E.auxDef_5041 ℓ h ι S) ≤ E.auxDef_5041 ℓ h κ (S.map (aux_sym_137 t)) := by
  change (h.e κ).symm ((h.e ι (E.auxDef_5041 ℓ h ι S)).map (aux_decl_46 ω t)) ≤
    (h.e κ).symm (A.aux_sym_2528 ℓ (E.st.e κ (S.map (aux_sym_137 t))))
  rw [aux_eq_lem_7506, (h.e κ).symm.le_iff_le, E.st.map, eq_of_matrix_lem_38 E.b_eq]
  exact A.aux_sym_6195 ℓ _ _

end AuxNs3692
end aux_sym_5167.aux_sym_10058

end

end

section

open scoped BigOperators ENNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module aux_sym_349

namespace AuxNs3692
variable {A : aux_sym_279} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : AuxNs3692 A.toAuxStruct53 𝔽 ω) (ℓ : Nat.Primes) {T' : aux_sym_223}
  (h : AuxNs1018 (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽)))

private theorem matrix_eq_lem_16 (c : 𝓞 𝔽) (hc : c ≠ 0) (S : E.B.M.Sub Unit) :
    (E.st.e Unit S).map (aux_sym_9362 ℚ (aux_decl_46 ω (Matrix.of fun _ _ : Unit => c))) = E.st.e Unit S := by
  have hc' : (algebraMap (𝓞 𝔽) 𝔽 c) ≠ 0 := by simpa using hc
  have ht : aux_sym_137 (Matrix.of fun _ _ : Unit => c) =
      (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix Unit Unit 𝔽) := by
    ext i j
    simp [aux_sym_137]
  rw [← eq_of_matrix_lem_38 E.b_eq, ← E.st.map, ht, matrix_eq_lem_203 hc']

private theorem matrix_le_lem_38 (c : 𝓞 𝔽) (hc : c ≠ 0) (S : E.B.M.Sub Unit) :
    (A.aux_sym_2528 ℓ (E.st.e Unit S)).map (aux_decl_46 ω (Matrix.of fun _ _ : Unit => c)) ≤
        A.aux_sym_2528 ℓ (E.st.e Unit S) := by
  have key := A.aux_sym_6195 ℓ (aux_decl_46 ω (Matrix.of fun _ _ : Unit => c)) (E.st.e Unit S)
  rwa [matrix_eq_lem_16 E c hc S] at key

private theorem matrix_finrank_lem (a : 𝓞 𝔽) (ha : a ≠ 0) (S : E.B.M.Sub Unit) :
    A.aux_sym_2528 ℓ (E.st.e Unit S) ⊓ ((A.pl ℓ).T.o.pow (Unit × Fin (finrank ℚ 𝔽))).map
        (aux_decl_46 ω (Matrix.of fun _ _ : Unit => a)) =
      (A.aux_sym_2528 ℓ (E.st.e Unit S)).map (aux_decl_46 ω (Matrix.of fun _ _ : Unit => a)) := by
  classical
  set T := (A.pl ℓ).T
  set aux_sym_5898 := A.aux_sym_2528 ℓ (E.st.e Unit S)
  set O := T.o.pow (Unit × Fin (finrank ℚ 𝔽))
  set R := aux_decl_46 ω (Matrix.of fun _ _ : Unit => a)
  have hpure := (A.fld_288 ℓ (E.st.e Unit S)).1
  have hC : aux_sym_5898 ∈ T.C _ := hpure.1
  have h_step_39400 : O ∈ T.C _ := aux_sym_223.aux_mem_lem_2553
  refine le_antisymm ?_ (le_inf (matrix_le_lem_38 E ℓ a ha S) (AuxStruct26.Sub.aux_lem_91 _ hpure.2.1))
  set Y := aux_sym_5898 ⊓ O.map R
  have hY : Y ∈ T.C _ := (T.C _).inf_mem hC (T.matrix_fld_28 R O h_step_39400)
  set Z := O ⊓ Y.aux_sym_254 R
  have aux_sym_5944 : Z ∈ T.C _ := T.aux_sym_1331 R O h_step_39400 Y hY
  have h_step_4428 : Z.map R = Y := by
    rw [AuxStruct26.Sub.eq_of_matrix_lem_378]
    exact inf_eq_right.2 inf_le_right
  obtain ⟨a', ha'⟩ : a ∣ (((Algebra.norm ℤ a).natAbs : ℕ) : 𝓞 𝔽) := by
    have key := Ideal.absNorm_mem (Ideal.span {a})
    rw [Ideal.absNorm_span_singleton] at key
    exact Ideal.mem_span_singleton.1 key
  set q : ℤ := ((Algebra.norm ℤ a).natAbs : ℤ)
  have hN : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hq : q ≠ 0 := by simpa [q] using hN
  have h_step_51665 : a' ≠ 0 := by
    rintro rfl
    rw [mul_zero, Nat.cast_eq_zero, Int.natAbs_eq_zero] at ha'
    exact hN ha'
  set R' := aux_decl_46 ω (Matrix.of fun _ _ : Unit => a')
  have h_step_10213 : R' * R = q • (1 : Matrix (Unit × Fin (finrank ℚ 𝔽)) (Unit × Fin (finrank ℚ 𝔽)) ℤ) := by
    have e1 : (Matrix.of fun _ _ : Unit => a') * (Matrix.of fun _ _ : Unit => a) =
        aux_sym_9362 (𝓞 𝔽) (q • (1 : Matrix Unit Unit ℤ)) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton, aux_sym_9362,
        Matrix.map_apply, Matrix.smul_apply, Subsingleton.elim i j, Matrix.one_apply_eq,
            smul_eq_mul, mul_one]
      rw [mul_comm, ← ha']
      exact (Int.cast_natCast _).symm
    show aux_decl_46 ω _ * aux_decl_46 ω _ = _
    rw [← eq_of_matrix_lem_824, e1, eq_of_matrix_lem_702, matrix_lem_101]
    exact Matrix.ext fun i j => by simp only [aux_sym_9362, Matrix.map_apply, Int.cast_id]
  have h1 : Z.map (q • 1) = T.aux_sym_9569 (padicValInt ℓ q) Z := A.aux_lem_13515 ℓ Z aux_sym_5944 q hq
  have h2 : aux_sym_5898 ⊓ O.map (q • 1) = T.aux_sym_9569 (padicValInt ℓ q) aux_sym_5898 := by
    rw [A.aux_lem_13515 ℓ O h_step_39400 q hq]
    exact hpure.2.2 _ (Nat.cast_nonneg _)
  have h3 : Z.map (q • 1) ≤ aux_sym_5898 ⊓ O.map (q • 1) := by
    rw [← h_step_10213, ← AuxStruct26.Sub.aux_eq_lem_195, ← AuxStruct26.Sub.aux_eq_lem_195, h_step_4428]
    exact le_inf ((AuxStruct26.Sub.aux_lem_91 _ inf_le_left).trans (matrix_le_lem_38 E ℓ a' h_step_51665 S))
      (AuxStruct26.Sub.aux_lem_91 _ inf_le_right)
  rw [h1, h2] at h3
  rw [← h_step_4428]
  exact AuxStruct26.Sub.aux_lem_91 _ ((aux_sym_223.aux_sym_4375 _ aux_sym_5944 hC).1 h3)

theorem matrix_finrank_lem_2 (hs : E.matrixNormEnnrealDef fun _ _ _ => True) (a : 𝓞 𝔽) (S : E.B.M.Sub Unit)
    (ha : a ≠ 0) :
    T'.rel (E.auxDef_5041 ℓ h Unit S) (h.matrixDef_42 ω (Matrix.of fun _ _ : Unit => a) T'.o) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / finrank ℚ 𝔽 * aux_sym_3844.aux_sym_6360 S) := by
  classical
  have hidx := hs ℓ Unit S a trivial ha
  have e1 : (a • (1 : Matrix Unit Unit (𝓞 𝔽))) = Matrix.of fun _ _ => a := by
    ext i j
    simp
  rw [e1] at hidx
  simp only [aux_sym_279.matrixEnnrealNnrealDef_2] at hidx
  rw [matrix_eq_lem_16 E a ha S] at hidx
  have hrel := h.rel (E.auxDef_5041 ℓ h Unit S) (h.matrixDef_42 ω (Matrix.of fun _ _ : Unit => a) T'.o)
  have aux_sym_9255 : h.e Unit (h.matrixDef_42 ω (Matrix.of fun _ _ : Unit => a) T'.o) =
      ((A.pl ℓ).T.o.pow (Unit × Fin (finrank ℚ 𝔽))).map
          (aux_decl_46 ω (Matrix.of fun _ _ : Unit => a)) := by
    rw [AuxNs1018.matrixDef_42, OrderIso.apply_symm_apply, h.aux_eq_lem_11988]
  rw [E.aux_eq_lem_7506, aux_sym_9255, ← (A.pl ℓ).T.fld_2898,
    matrix_finrank_lem E ℓ a ha S, hidx, Fintype.card_fin] at hrel
  have hd : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  rw [show (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / finrank ℚ 𝔽 * aux_sym_3844.aux_sym_6360 S =
      padicValInt ℓ (Algebra.norm ℤ a) * aux_sym_3844.aux_sym_6360 S / finrank ℚ 𝔽 by
        ring, ENNReal.ofReal_div_of_pos hd,
    ENNReal.ofReal_natCast, ENNReal.eq_div_iff (by exact_mod_cast hd.ne')
        (ENNReal.natCast_ne_top _)]
  exact hrel

end AuxNs3692
end aux_sym_5167.aux_sym_10058

end

end
