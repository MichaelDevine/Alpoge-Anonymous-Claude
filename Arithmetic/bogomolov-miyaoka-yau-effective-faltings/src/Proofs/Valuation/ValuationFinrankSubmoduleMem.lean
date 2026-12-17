import Proofs.General.AuxDefs32

noncomputable section
namespace aux_sym_5167.AuxNs99.ValuationFinrankNs4
open aux_sym_6463.V Module
open scoped Classical

theorem submodule_mem_of_finrank_lin_indep_lem {k A I : Type} [Field k] [AddCommGroup A] [Module k A] [FiniteDimensional k A] [Fintype I]
    (δ : A →ₗ[k] (I → k)) (hδ : Function.Surjective δ) {n : ℕ} (r : Fin n → A) (hr : LinearIndependent k r)
    (h0 : ∀ i, δ (r i) = 0) (hn : finrank k A ≤ n + Fintype.card I) {y : A} (hy : δ y = 0) :
    y ∈ Submodule.span k (Set.range r) := by
  have le : Submodule.span k (Set.range r) ≤ LinearMap.ker δ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact h0 i
  have e1 := LinearMap.finrank_range_add_finrank_ker δ
  rw [LinearMap.range_eq_top.2 hδ, finrank_top, finrank_fintype_fun_eq_card] at e1
  have e2 := finrank_span_eq_card hr
  rw [Fintype.card_fin] at e2
  rw [Submodule.eq_of_le_of_finrank_le le (by omega)]
  exact hy

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F]

omit [IsAlgClosed k] [aux_sym_6047 k F] in
theorem aux_le_lem_62 {D : aux_sym_4569 k F} {P : aux_sym_360 k F} {t y : F} (ht : t ≠ 0) (hD : D P = -P.aux_sym_61 t) (hy : y ∈ aux_sym_2217 D) :
    P.1 (y / t) ≤ 1 := by
  rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 ht), P.aux_eq_lem_12141 ht, ← hD]
  exact hy P

omit [IsAlgClosed k] [aux_sym_6047 k F] in
theorem lt_of_exp_lem_5 {P : aux_sym_360 k F} {t y : F} {n : ℤ} (ht : t ≠ 0) (hD : n < -P.aux_sym_61 t) (hy : P.1 y ≤ WithZero.exp n) :
    P.1 (y / t) < 1 := by
  rw [map_div₀, div_lt_one₀ ((Valuation.pos_iff _).2 ht), P.aux_eq_lem_12141 ht]
  exact hy.trans_lt (WithZero.exp_lt_exp.2 hD)

def aux_sym_42 (D : aux_sym_4569 k F) (P : aux_sym_360 k F) (t : F) (ht : t ≠ 0) (hD : D P = -P.aux_sym_61 t) : aux_sym_2217 D →ₗ[k] k where
  toFun y := P.ev (y / t)
  map_add' y z := by
    rw [Submodule.coe_add, add_div, P.aux_sym_3258 (aux_le_lem_62 ht hD y.2) (aux_le_lem_62 ht hD z.2)]
  map_smul' a y := by
    rw [Submodule.coe_smul, Algebra.smul_def, mul_div_assoc, P.aux_sym_3137 (alg_hom_le_lem_19 P a) (aux_le_lem_62 ht hD y.2),
      P.aux_sym_4299 (a := a) (by simp)]
    rfl

omit [IsAlgClosed k] [aux_sym_6047 k F] in
theorem sum_eq_of_finset_lem_91 (A : Finset (aux_sym_360 k F)) (P : aux_sym_360 k F) : (∑ R ∈ A, aux_sym_283 R) P = if P ∈ A then 1 else 0 := by
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

omit [IsAlgClosed k] [aux_sym_6047 k F] in
theorem card_sum_eq_of_finset_lem_8 (A : Finset (aux_sym_360 k F)) : (∑ R ∈ A, aux_sym_283 R).degree = A.card := by
  simp [map_sum]

theorem aux_sym_7059 [CharZero k] (aux_sym_5952 : AuxNs1114) (D : aux_sym_4569 k F) (A : Finset (aux_sym_360 k F)) (t : aux_sym_360 k F → F)
    (ht : ∀ P, t P ≠ 0) (hD : ∀ P, D P = -P.aux_sym_61 (t P)) (hd : 2 * (aux_sym_2928 k F : ℤ) - 1 + A.card ≤ D.degree)
    (w : aux_sym_360 k F → k) : ∃ y ∈ aux_sym_2217 D, ∀ P ∈ A, P.ev (y / t P) = w P := by
  obtain ⟨y, hy, h⟩ := (aux_sym_5952 k F).2 D (D - ∑ R ∈ A, aux_sym_283 R) (fun P => by
      rw [Finsupp.sub_apply, sum_eq_of_finset_lem_91]; split_ifs <;> omega) (by rw [map_sub, card_sum_eq_of_finset_lem_8]; omega)
    (fun P => algebraMap k F (w P) * t P) (fun P => by
      rw [map_mul, P.aux_eq_lem_12141 (ht P), ← hD]
      exact mul_le_of_le_one_left' (alg_hom_le_lem_19 P _))
  refine ⟨y, hy, fun P hP => P.aux_sym_4299 ?_⟩
  have := lt_of_exp_lem_5 (P := P) (ht P) (n := (D - ∑ R ∈ A, aux_sym_283 R) P) (by
    rw [Finsupp.sub_apply, sum_eq_of_finset_lem_91, ite_eq_left hP, hD]; omega) (h P)
  rw [Valuation.map_sub_swap]
  simpa [sub_div, ht P] using this

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

theorem aux_injective_lem_5 (V : AuxNs5 L W) : Function.Injective fun P => (⟨V, P⟩ : AuxNs364 L W) := fun _ _ e =>
  eq_of_heq (Sigma.mk.inj e).2

def aux_sym_124 (N : Finset (AuxNs364 L W)) (V : AuxNs5 L W) : Finset (aux_sym_360 (IsLocalRing.ResidueField W) V.auxDef_206) :=
  N.preimage (fun P => ⟨V, P⟩) (aux_injective_lem_5 V).injOn

theorem aux_iff_lem_755 {N : Finset (AuxNs364 L W)} {V : AuxNs5 L W} {P} : P ∈ aux_sym_124 N V ↔ ⟨V, P⟩ ∈ N := Finset.mem_preimage

theorem card_lem_101 {f : L} {m : ℕ} {Q : Fin m → aux_sym_360 K L} (ν : AuxNs6813 W f Q) (V : AuxNs5 L W) :
    ((aux_sym_124 ν.N V).card : ℤ) ≤ ν.aux_decl_114 V :=
  Int.ofNat_le.2 (Finset.card_le_card_of_injOn (fun P => (⟨V, P⟩ : AuxNs364 L W))
    (fun P hP => by simpa using aux_iff_lem_755.1 hP) (aux_injective_lem_5 V).injOn)

theorem sum_lem_128 (V : AuxNs5 L W) {n : ℕ} (e : Fin n → L) (he : ∀ i, e i ∈ V.V) (a : Fin n → W) :
    (∑ i, (a i : K) • e i) ∈ V.V ∧
      V.aux_sym_27 (∑ i, (a i : K) • e i) = ∑ i, IsLocalRing.residue W (a i) • V.aux_sym_27 (e i) := by
  have e1 : (∑ i, (a i : K) • e i) = ((∑ i, V.aux_sym_362 (a i) * ⟨e i, he i⟩ : V.V) : L) := by
    rw [AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun i _ => Algebra.smul_def _ _
  rw [e1, V.aux_eq_lem_15568, map_sum]
  refine ⟨Subtype.property _, Finset.sum_congr rfl fun i _ => ?_⟩
  rw [map_mul, V.aux_eq_lem_3681 (he i), Algebra.smul_def]
  rfl

end aux_sym_5167.AuxNs99.ValuationFinrankNs4
