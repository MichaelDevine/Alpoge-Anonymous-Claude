module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyDefs
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace38
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEq15
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly31
public import Proofs.General.AuxLemmas740

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {s : AuxNs1294} {d : ℕ} {Ω : Type}

private theorem AuxStruct253.of_number_field_place_lem_2 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {n : ℕ}
    {E : Submodule F K} {Λ : Submodule (𝓞 F) K} {N : InfinitePlace F → K → ℝ} {Q Q' : ℝ} {f : Fin n → K}
    {lam : Fin n → ℝ} (h : AuxStruct253 E Λ N Q f lam) (hQ : Q ≤ Q') (hN : ∀ v x, 0 ≤ N v x) :
    AuxStruct253 E Λ N Q' f lam where
  linearIndependent := h.linearIndependent
  span_eq := h.span_eq
  mem := h.mem
  index := by
    obtain ⟨N₀, h0, hle, hs⟩ := h.index
    exact ⟨N₀, h0, hle.trans hQ, hs⟩
  norm_le := h.norm_le
  aux_sym_9849 v c a := (h.aux_sym_9849 v c a).trans (mul_le_mul_of_nonneg_right hQ (hN v _))

theorem AuxStruct320.aux_eq_lem_7066 (hT : AuxStruct81) (V : AuxStruct320 s d Ω) :
    ∃ W : AuxNs1083 hT s d Ω, W.toAuxStruct320 = V := by
  classical
  have hg := s.σ.two_le
  have hcov : ∀ o, ∃ G G', (V.X o).AuxNs6201 (V.e o) (V.aux_sym_7090 (s.σ.base 0)) G ∧
      (V.X o).AuxNs6201 (V.e o) (V.aux_sym_7090 (s.σ.base 1)) G' ∧
      (V.X o).AuxNs295 (V.e o) (V.aux_sym_7090 (s.σ.base 0)) (V.aux_sym_7090 (s.σ.base 1)) G G' := fun o =>
    ⟨_, _, (V.C o).aux_sym_4741 _, (V.C o).aux_sym_4741 _, (V.C o).covers⟩
  have hdisc : ∀ o, (1 : ℝ) ≤ ((discr (V.X o).F).natAbs : ℝ) := fun o => by
    exact_mod_cast Int.natAbs_pos.2 (discr_ne_zero (V.X o).F)
  have aux_sym_5417 : ∀ o, Real.log ((discr (V.X o).F).natAbs : ℝ) ≤ 1 * max 1 (V.J o) := fun o => by
    have h1 := (V.X o).aux_le_lem_6340
    have h2 := V.size_le o
    simp only [aux_sym_5167.aux_sym_349.aux_sym_7133] at h1
    rw [Nat.cast_natAbs, one_mul]
    push_cast
    linarith [le_max_right 1 (V.J o)]
  have key : ∀ k : AuxNs175 s.σ.g, ∃ (c : ℕ) (f : ∀ o, Fin (auxDef_6044 s.σ.g k.1) → (V.X o).K)
      (lam : Ω → Fin (auxDef_6044 s.σ.g k.1) → ℝ) (C : ℝ),
        (∀ a, AuxNs694 V.X V.J V.e (V.aux_sym_7090 s.σ.aux_decl_918) k.1 fun o => f o a) ∧ ∀ o,
        AuxStruct253 ((V.X o).aux_sym_4787 k.1) (((V.C o).aux_sym_2690 hT).aux_decl_422 ((V.X o).aux_sym_4787 k.1) k.1)
          (((V.C o).aux_sym_2690 hT).norm s.aux_sym_4591 k.1) (c * ((discr (V.X o).F).natAbs : ℝ) ^ c) (f o) (lam o) ∧
        ∀ a, 0 < lam o a ∧ |Real.log (lam o a)| ≤ C * V.J o := by
    intro k
    have hk := Finset.mem_Icc.1 k.2
    obtain ⟨b, hb, hbo⟩ := submodule_lin_indep_eq_lem_2 hg V.aux_lem_395 hcov (k := k.1) (by omega)
    obtain ⟨c, hc⟩ := AuxNs6782.number_field_matrix_le_lem_4 (auxDef_6044 s.σ.g k.1) d
    have h_step_25156 : s.σ.auxDef_1669 * s.β.d * (k.1 * s.aux_decl_836) ≤ s.aux_sym_4591 := by
      have hk' : k.1 ≤ 8 * s.σ.auxDef_1669 + 2 := by
        unfold AuxNs38.auxDef_1669
        omega
      have hF : 0 < Fintype.card (auxDef_12251 s.σ.g) := Fintype.card_pos
      unfold AuxNs1294.aux_sym_4591 AuxNs1294.auxDef_3911
      calc s.σ.auxDef_1669 * s.β.d * (k.1 * s.aux_decl_836)
          ≤ (s.σ.auxDef_1669 * s.β.d + 1) * ((8 * s.σ.auxDef_1669 + 2) * s.aux_decl_836) :=
            Nat.mul_le_mul (Nat.le_succ _) (Nat.mul_le_mul_right _ hk')
        _ ≤ Fintype.card (auxDef_12251 s.σ.g) * (s.σ.auxDef_1669 * s.β.d + 1) *
            ((8 * s.σ.auxDef_1669 + 2) * s.aux_decl_836) := by
          rw [mul_assoc]
          exact Nat.le_mul_of_pos_left _ hF
    obtain ⟨f, lam, P, -, C, -, h⟩ := hc s.auxDef_1933 _ _ s.aux_sym_4591 k.1 Ω (fun o => (V.X o).F)
      (fun o => (V.X o).K) V.J (fun o => (V.C o).aux_sym_2690 hT) (fun o => (V.X o).aux_sym_4787 k.1) (fun o a => b a o) 1 h_step_25156
      (fun o => (V.X o).finrank_eq) aux_sym_5417 (fun o => (V.C o).aux_lem_24653 hT k.1) (fun o => (hbo o).1)
      (fun o => (hbo o).2) fun c₀ γ _ i => V.coeff_prod_mem_lem hT c₀ hb γ i
    refine ⟨c, f, lam, C, fun a => ⟨fun o => ?_, ?_⟩, fun o => ⟨(h o).1, fun a => ?_⟩⟩
    · rw [← (h o).1.span_eq]
      exact Submodule.subset_span ⟨a, rfl⟩
    · convert sum_mem fun i (_ : i ∈ Finset.univ) => AuxNs1696.aux_lem_590 (P a i) (hb i).bounded using 1
      funext o
      rw [(h o).2.1 a, Finset.sum_div]
      simp [Finset.sum_apply, smul_div_assoc]
    · obtain ⟨h1, h2⟩ := (h o).2.2 a
      exact ⟨h1, by rwa [max_eq_right (V.aux_sym_95 o)] at h2⟩
  choose c f lam C aux_sym_7917 h_step_2030 using key
  refine ⟨{ toAuxStruct320 := V
            f := fun o i => f i.1 o i.2
            lam := fun o i => lam i.1 o i.2
            aux_sym_7170 := ∑ k, c k
            aux_sym_10485 := ∑ k, |C k|
            reduced := fun o k => ?_
            bounded := fun i => aux_sym_7917 i.1 i.2
            aux_sym_9855 := fun o i => ((h_step_2030 i.1 o).2 i.2).1
            aux_sym_2587 := fun o i => ?_ }, rfl⟩
  · have hle : c k ≤ ∑ k, c k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    refine (h_step_2030 k o).1.of_number_field_place_lem_2 ?_ fun v x => AuxNs6782.norm_le_lem_4 x
    exact mul_le_mul (by exact_mod_cast hle) (pow_le_pow_right₀ (hdisc o) hle) (by positivity) (by positivity)
  · have hC : C i.1 ≤ ∑ k, |C k| :=
      (le_abs_self _).trans (Finset.single_le_sum (fun k _ => abs_nonneg (C k)) (Finset.mem_univ i.1))
    exact ((h_step_2030 i.1 o).2 i.2).2.trans (mul_le_mul_of_nonneg_right hC (zero_le_one.trans (V.aux_sym_95 o)))

end aux_sym_5167.aux_sym_3096
