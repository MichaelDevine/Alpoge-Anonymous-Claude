import Proofs.General.AuxModule9

namespace AuxNs4304

open Matrix AuxNs1944 aux_sym_2950 aux_sym_2950.T aux_sym_1701 AuxNs2092.K aux_sym_9917 aux_sym_9917.J aux_sym_9917.J.aux_sym_7615 aux_sym_4240 aux_sym_4240.aux_sym_7528
open MatrixLinearMapNs2 (aux_sym_151 aux_mem_lem_2119 aux_sym_6682)
open scoped ComplexOrder

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {K : AuxStruct297} {e : aux_sym_4014 →+* ℂ}

private theorem matrix_linear_map_eq_lem_5 {A : Type} [AddCommGroup A] {j : V (Fin g) →+ A} {σ : RingAut ℂ}
    {φ : AuxNs1944.aux_sym_34 (e '' K) →* Module.End ℤ A} (h : aux_sym_10526 Ω j φ) (hσ : ∀ z ∈ K, σ (e z) = e z) :
    ∃ (H : Matrix (Fin g) (Fin g) ℂ) (B : LinearMap.BilinForm ℝ (V (Fin g))), H.PosSemidef ∧
      (∀ a b, B a b = (aux_sym_106 H (aux_sym_5201 Ω a) (aux_sym_5201 Ω b)).im) ∧ aux_sym_7615.Int j B ∧ aux_sym_7730 j φ B σ := by
  classical
  obtain ⟨P, hP⟩ := h.sg.aux_lem_29120
  obtain ⟨m, m0, hm⟩ := h.ker.2
  let Λ : AddSubgroup (Fin g → ℂ) := j.ker.map P.toLinearEquiv.toLinearMap.toAddMonoidHom
  have lt : AuxNs420 Λ := by
    refine ⟨discreteTopology_iff_isOpen_singleton_zero.2 ?_, eq_top_iff.2 fun z _ => ?_⟩
    · convert (Metric.isOpen_ball (x := 0) (ε := 1)).preimage
        (P.symm.continuous.comp (continuous_subtype_val (p := (· ∈ Λ)))) using 1
      ext ⟨_, a, ha, rfl⟩
      obtain ⟨l, rfl⟩ := MvpolyMatrixNs57.aux_sym_9014 (h.ker.1 ha)
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Function.comp_apply, mem_ball_zero_iff,
        Subtype.ext_iff]
      change P (aux_sym_5846 l) = 0 ↔ ‖P.symm (P (aux_sym_5846 l))‖ < 1
      rw [P.symm_apply_apply, map_eq_zero_iff P P.injective]
      refine ⟨fun e => by simp [e], fun e => ?_⟩
      have k : ∀ x : ℤ, ‖(x : ℝ)‖ < 1 → (x : ℝ) = 0 := fun x hx => by
        rw [Real.norm_eq_abs] at hx
        exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast hx)
      exact Prod.ext (funext fun i => k _ (((norm_le_pi_norm _ i).trans (norm_fst_le _)).trans_lt e))
        (funext fun i => k _ (((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans_lt e))
    · obtain ⟨a, rfl⟩ := P.surjective z
      rw [← (aux_sym_151 g).sum_repr a, map_sum]
      refine sum_mem fun i _ => ?_
      rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 m0 : (m : ℝ) ≠ 0) (aux_sym_151 g i), map_smul, map_smul,
        Nat.cast_smul_eq_nsmul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, hm _ (aux_mem_lem_2119 i), rfl⟩))
  let G : AddSubgroup ((Fin g → ℂ) × V (Fin g)) :=
    ((φ ⟨σ, aux_decl_371 hσ⟩).toAddMonoidHom.comp (j.comp (AddMonoidHom.snd _ _))).eqLocus
      (j.comp (P.symm.toLinearEquiv.toLinearMap.toAddMonoidHom.comp (AddMonoidHom.fst _ _)))
  have aux_sym_6281 {z a} : (z, a) ∈ G ↔ φ ⟨σ, aux_decl_371 hσ⟩ (j a) = j (P.symm z) := Iff.rfl
  have cg : aux_sym_2711 Ω σ Λ j.ker G := ⟨h.sg, lt, h.ker,
    fun z => (aux_exists_lem_391 h hσ (P.symm z)).2.imp fun _ k => k.2,
    fun a => (aux_exists_lem_391 h hσ a).1.elim fun a' k => ⟨P a', aux_sym_6281.2 (by rw [P.symm_apply_apply, k.2])⟩,
    fun z => by
      rw [aux_sym_6281, map_zero, map_zero]
      exact ⟨fun k => ⟨_, k.symm, P.apply_symm_apply z⟩, by
        rintro ⟨l, hl, rfl⟩
        exact (hl.symm.trans (congrArg j (P.symm_apply_apply l).symm))⟩,
    fun a => by rw [aux_sym_6281, map_zero, map_zero, map_eq_zero_iff _ (inj _)]; rfl,
    fun x => (h.aux_sym_5811 ⟨σ, aux_decl_371 hσ⟩ x).imp fun q k => k.mono fun z k => ⟨k.1, fun a c =>
      k.2 a _ c (hP ▸ P.apply_symm_apply z)⟩⟩
  obtain ⟨H, ϑ, aux_sym_6746, -, aux_sym_1492, aux_sym_4257⟩ := cg.aux_sym_1413
  let A : LinearMap.BilinForm ℝ (V (Fin g)) := LinearMap.mk₂ ℝ (fun a b => (aux_sym_106 H (P a) (P b)).im)
    (fun _ _ _ => by simp [aux_sym_106, mulVec_add]) (fun _ _ _ => by simp [aux_sym_106, mulVec_smul])
    (fun _ _ _ => by simp [aux_sym_106]) fun _ _ _ => by simp [aux_sym_106]
  have t0 : ϑ ≠ 0 := fun z => by
    obtain ⟨c, hc⟩ := aux_sym_1492 0 0 G.zero_mem
    exact (aux_lem_33308 h.sg).ne 0 (funext fun b => by simpa [z] using congrFun hc b)
  have int : aux_sym_7615.Int j A := fun a ha b hb => (aux_sym_3548.aux_sym_233 aux_sym_6746 lt t0).2.1 _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  refine ⟨H, A, (aux_sym_3548.aux_sym_233 aux_sym_6746 lt t0).1, fun a b => hP ▸ rfl, int, of_linear_map_lem_2 hσ int fun n n0 => ?_⟩
  obtain ⟨U, d, hU⟩ := aux_sym_4257 n n0
  have p (x) : P ((P.symm.toLinearEquiv.toLinearMap ∘ₗ U) x) = U x := P.apply_symm_apply _
  exact ⟨P.symm.toLinearEquiv.toLinearMap ∘ₗ U, fun a ha => ⟨⟨aux_decl_371 hσ, (hU a ha).1⟩, fun b hb =>
    ((hU a ha).2.2 b hb).trans (by rw [← p a, ← p b]; rfl)⟩⟩

def complexDef_198 {A : AuxNs4256 K} (j : V (Fin g) →+ AuxStruct232 A e) (γ : AuxNs181 K) (σ : RingAut ℂ)
    (B : V (Fin g) → V (Fin g) → ℝ) : Prop :=
  ∀ (n : ℕ) (P Q : AuxNs372.AuxStruct92 A) a b a' b', n ≠ 0 → n • P = 0 → n • Q = 0 → AuxNs372.aux_sym_3628.map A e rfl P = j a →
    AuxNs372.aux_sym_3628.map A e rfl Q = j b → AuxNs372.aux_sym_3628.map A e rfl (γ • P) = j a' → AuxNs372.aux_sym_3628.map A e rfl (γ • Q) = j b' →
      σ (ex (16 * sym a b) ^ (2 * n)) = ex (B a' b') ^ (2 * n)

open CategoryTheory in
theorem matrix_linear_map_eq_zero_of_number_field_lem [NumberField K] {A : AuxNs4256 K} {j : V (Fin g) →+ AuxStruct232 A e} (t : aux_sym_1065 A Ω j) (γ : AuxNs181 K) :
    ∃ σ : RingAut ℂ, (∀ z, σ (e z) = e (γ.1 z)) ∧
      (∃ (H : Matrix (Fin g) (Fin g) ℂ) (B : LinearMap.BilinForm ℝ (V (Fin g))), H.PosSemidef ∧
        (∀ a b, B a b = (aux_sym_106 H (aux_sym_5201 Ω a) (aux_sym_5201 Ω b)).im) ∧ aux_sym_7615.Int j B ∧ complexDef_198 j γ σ fun a b => B a b) ∧
      ((∀ P : AuxNs372.AuxStruct92 A, 8 • P = 0 → γ • P = P) → σ Complex.I = Complex.I →
        complexDef_198 j γ σ fun a b => 16 * sym a b) := by
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := AuxNs372.aux_sym_3628.map A (i := algebraMap K aux_sym_4014) e rfl
  have inj : Function.Injective io := AuxNs372.injective_of_ring_hom_lem_3 A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : AuxStruct232 A e} (q : n • y = 0) : ∃ P, io P = y :=
    AuxNs372.eq_of_ring_hom_alg_hom_lem_50 (AuxNs372.aux_lem_16877 aux_sym_199) rfl z q
  have fx (σ : AuxNs1944.aux_sym_34 (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : AuxNs1944.aux_sym_34 (e '' K) →* Module.End ℤ (AuxStruct232 A e) :=
    { toFun σ := (aux_sym_4629 A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => AuxNs372.aux_sym_3628.ext (by
        change AuxNs372.schemeRingHomDef_27 (RingHom.id ℂ) ≫ P.aux_decl_92 = _
        simp [AuxNs372.schemeRingHomDef_27])
      map_mul' σ τ := LinearMap.ext fun P => AuxNs372.aux_sym_3628.ext (by
        change AuxNs372.schemeRingHomDef_27 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.aux_decl_92 =
          AuxNs372.schemeRingHomDef_27 (σ.1 : ℂ →+* ℂ) ≫ AuxNs372.schemeRingHomDef_27 (τ.1 : ℂ →+* ℂ) ≫ P.aux_decl_92
        simp [AuxNs372.schemeRingHomDef_27]) }
  have aux_sym_8265 (σ : AuxNs1944.aux_sym_34 (e '' K)) (ν : AuxNs181 K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := AuxNs372.aux_sym_3628.ext (by
    change AuxNs372.schemeRingHomDef_27 (σ.1 : ℂ →+* ℂ) ≫ AuxNs372.schemeRingHomDef_27 e ≫ _ =
      AuxNs372.schemeRingHomDef_27 e ≫ AuxNs372.schemeRingHomDef_27 (ν.1 : aux_sym_4014 →+* aux_sym_4014) ≫ _
    rw [← Category.assoc, ← Category.assoc, AuxNs372.AuxNs335.aux_eq_lem_7905, AuxNs372.AuxNs335.aux_eq_lem_7905]
    congr 2
    exact RingHom.ext q)
  have ga : J.aux_sym_10526 Ω j φ := ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.aux_sym_1139 _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := AuxNs372.aux_lem_8912 P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := eq_of_ring_hom_complex_lem_51 e (fx σ)
      rw [aux_sym_8265 σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.aux_decl_295 (fx σ)⟩
  obtain ⟨σ, hσ⟩ := complex_eq_of_ring_hom_lem_21 e γ.1
  have aux_sym_4243 : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  have key {B} (h : aux_sym_7730 j φ B σ) : complexDef_198 j γ σ fun a b => B a b :=
    fun n P Q a b a' b' n0 hP hQ ha hb ha' hb' => h n a b a' b' n0
      (by rw [map_nsmul, ← ha, ← map_nsmul, hP, map_zero]) (by rw [map_nsmul, ← hb, ← map_nsmul, hQ, map_zero])
      ⟨aux_sym_7615.aux_decl_371 aux_sym_4243, by rw [← ha, ← ha']; exact aux_sym_8265 _ γ hσ P⟩ ⟨aux_sym_7615.aux_decl_371 aux_sym_4243, by rw [← hb, ← hb']; exact aux_sym_8265 _ γ hσ Q⟩
  obtain ⟨H, B, h₁, h₂, h₃, h₄⟩ := matrix_linear_map_eq_lem_5 ga aux_sym_4243
  refine ⟨σ, hσ, ⟨H, B, h₁, h₂, h₃, key h₄⟩, fun f i => key (of_number_field_matrix_lem_8 ga ⟨σ, aux_sym_7615.aux_decl_371 aux_sym_4243⟩ (fun a ha => ?_) i)⟩
  rw [map_nsmul] at ha
  obtain ⟨P, hP⟩ := alg (by decide) ha
  rw [← hP, aux_sym_8265 _ γ hσ, f P (inj (by rw [map_nsmul, hP, ha, map_zero]))]

end AuxNs4304
