import Proofs.General.AuxDefs62
import Proofs.Matrix.MatrixLinearMapRingHomDefs
import Proofs.MvPolynomial.MvpolyMatrixLinearMap21
import Proofs.Matrix.MatrixDetLinearMap21

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.N
open Matrix Complex Filter Topology aux_sym_6671 aux_sym_6671.N aux_sym_6671.N.MatrixDetNs5 aux_sym_6671.aux_sym_2902.aux_sym_6279 AuxNs6218
open aux_sym_9078 (aux_sym_3628 aux_sym_5591 aux_sym_5808)
open aux_sym_9078.AuxNs20 (aux_sym_8398)
open aux_sym_6671.N.AuxNs1064 (mvpolySubalgebraComplexDef_4 aux_sym_283)

section
variable {D D' E : AuxStruct54} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : aux_sym_2902.auxDef_688 e) {a : aux_sym_5046 D.n ℂ} {b : aux_sym_5046 D'.n ℂ}
theorem complex_of_subalgebra_lem {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {a : X → aux_sym_5046 D.n ℂ} {b : X → aux_sym_5046 D'.n ℂ} (u : aux_sym_5904 𝓡 a) (v : aux_sym_5904 𝓡 b) :
    aux_sym_5904 𝓡 fun x => aux_sym_6869 ℂ e (a x, b x) := fun i j => by
  obtain ⟨i | i, rfl⟩ := e.surjective i <;> obtain ⟨j | j, rfl⟩ := e.surjective j <;> simp only [aux_sym_10721]
  exacts [u i j, zero_mem _, zero_mem _, v i j]
theorem aux_lem_18046 {α : Type} {x : aux_sym_3583 D.n α} {x' : aux_sym_3583 D'.n α} {P : α → Prop} (u : ∀ i, P (x i)) (v : ∀ i, P (x' i)) (i : Fin E.n) :
    P (aux_sym_5035 e x x' i) := by
  obtain ⟨i | i, rfl⟩ := e.surjective i <;> rw [aux_eq_lem_15578]
  exacts [u i, v i]
include h
theorem complex_lem_355 (u : AuxNs120 D a) (v : AuxNs120 D' b) : AuxNs120 E (aux_sym_6869 ℂ e (a, b)) := ⟨by rw [det_eq_lem_39]; exact u.1.mul v.1, fun z => by
  obtain ⟨x, x', rfl⟩ := aux_sym_1815 e z
  rw [aux_eq_lem_2886, aux_eq_lem_1883 h, aux_eq_lem_1883 h, ← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, u.2, v.2]⟩
theorem complex_lem_315 {x y x' y'} (u : complexDef_122 D a x y) (v : complexDef_122 D' b x' y') : complexDef_122 E (aux_sym_6869 ℂ e (a, b)) (aux_sym_5035 e x x') (aux_sym_5035 e y y') :=
  ⟨(aux_iff_lem_1557 h _ _).2 ⟨u.1, v.1⟩, by rw [complex_eq_lem_518 h, aux_eq_lem_7802, aux_eq_lem_7802, aux_eq_lem_2886, aux_eq_lem_2964, aux_eq_lem_2886, u.2, v.2]⟩
end

variable {g r K : ℕ} {B : AuxNs6218 g} {α α' κ κ' : Type}
def linearMapComplexDef_44 : aux_sym_3628 (g + r) →ₗ[ℂ] aux_sym_3628 g := ⟨⟨aux_sym_2832.aux_sym_358, fun _ _ => rfl⟩, fun _ _ => rfl⟩
def auxDef_10998 {G : ℕ} : aux_sym_3628 G →ₗ[ℂ] aux_sym_2832.AuxNs119 G → ℂ := ⟨⟨aux_sym_2832.aux_sym_261, fun _ _ => rfl⟩, fun _ _ => rfl⟩
def aux_decl_561 {V : Type} [AddCommGroup V] [Module ℂ V] (A : V →ₗ[ℂ] κ → ℂ) (A' : V →ₗ[ℂ] κ' → ℂ) : V →ₗ[ℂ] κ ⊕ κ' → ℂ :=
  ⟨⟨fun x => Sum.elim (A x) (A' x), fun x y => funext (Sum.rec (congrFun (A.map_add x y)) (congrFun (A'.map_add x y)))⟩,
    fun c x => funext (Sum.rec (congrFun (A.map_smul c x)) (congrFun (A'.map_smul c x)))⟩
theorem aux_lem_4089 {x : B.P r} (h : x ∈ B.X r) : B.aux_decl_311 x ∈ B.E.X := (B.aux_sym_10405.2.1 _ _).2 ⟨B.aux_sym_10830.2.2.2.2.1.1 h.1.2, h.2⟩

structure complex_aux_3 (Θ : B.P r → α → ℂ) (X : (Fin K → ℂ) → B.P r) (Λ : (Fin K → ℂ) →ₗ[ℂ] aux_sym_3628 (g + r)) (z₀ : aux_sym_3583 B.E.n ℝ)
    (G : (Fin K → ℂ) → aux_sym_5046 B.E.n ℂ) (Z : (Fin K → ℂ) →ₗ[ℂ] aux_sym_3583 B.E.n ℂ) (A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ) (aux_sym_10149 : (Fin K → ℂ) → Prop)
    (𝔉 : Set (Fin K → ℂ)) (c : ℝ) (F : (Fin K → ℂ) → α → ℂ) : Prop where
  mem : z₀ ∈ B.E.X
  fst : ∀ ζ, (X ζ).1 = Λ ζ
  int : (∀ ζ, aux_sym_1421 ζ → ∀ a b, Λ ζ a b ∈ (⊥ : Subring ℂ)) ∧ complexDef_271 Z ∧ complexDef_271 A
  pm : ∀ (σ : Type) ζ, aux_sym_9621 (mvpolySubalgebraComplexDef_4 σ) ζ → aux_sym_5904 (mvpolySubalgebraComplexDef_4 σ) (fun x => G (ζ x)) ∧ AuxNs217 (mvpolySubalgebraComplexDef_4 σ) fun x => aux_sym_10149 (ζ x)
  aut : ∀ ζ, AuxNs120 B.E (G ζ)
  add : ∀ ζ s, A s = 0 → G (ζ + s) = B.E.e2 (Z s) * G ζ ∧ (aux_sym_10149 ζ → aux_sym_10149 (ζ + s))
  box : ∀ ζ ∈ 𝔉, Box c ζ ∧ (∀ k, ‖A ζ k‖ ≤ c) ∧ ‖Z ζ + (2 * I) • aux_sym_135 (B.aux_decl_311 (X ζ))‖ ≤ c ∧ aux_sym_10149 ζ
  aux_sym_8474 : ∀ ζ : ℂ → Fin K → ℂ, AnalyticAt ℂ ζ 0 → ζ 0 ∈ 𝔉 → AnalyticAt ℂ (fun s => aux_decl_368 (X (ζ s))) 0 ∧ ∀ᶠ s in 𝓝 0,
    X (ζ s) ∈ B.X r ∧ complexDef_122 B.E (G (ζ s)) z₀ (B.aux_decl_311 (X (ζ s))) ∧ aux_sym_5591 (F (aux_sym_8398 (ζ s))) (Θ (X (ζ s))) ∧
      (aux_sym_10149 (ζ s) → X (ζ s) = X (ζ 0) → ζ s = ζ 0)
  aux_sym_5420 : ∀ q ∈ closure (aux_sym_8398 '' 𝔉), aux_sym_9621 (subalgebraComplexAnalyticDef_2 q) F
def aux_sym_1681 (Θ : B.P r → α → ℂ) (𝔊 : Set (B.P r)) : Prop := ∃ (K : ℕ) (κ : Type) (_ : Fintype κ), ∃ X Λ z₀ G Z A aux_sym_10149 𝔉 c F,
  complex_aux_3 (K := K) (κ := κ) Θ X Λ z₀ G Z A aux_sym_10149 𝔉 c F ∧ 𝔊 ⊆ X '' 𝔉

theorem mem_of_complex_lem_88 {K' : ℕ} (e : Fin K' → Fin K) {𝔉 : Set (Fin K → ℂ)} {h_step_26666 : Set (Fin K' → ℂ)} {F : (Fin K' → ℂ) → α → ℂ}
    (h : ∀ q ∈ closure (aux_sym_8398 '' h_step_26666), aux_sym_9621 (subalgebraComplexAnalyticDef_2 q) F) (s : ∀ ζ ∈ 𝔉, ζ ∘ e ∈ h_step_26666) : ∀ q ∈ closure (aux_sym_8398 '' 𝔉),
      aux_sym_9621 (subalgebraComplexAnalyticDef_2 q) fun q => F (q ∘ e) := fun q hq i => by
  have a : ∀ q, AnalyticAt ℂ (fun q : Fin K → ℂ => q ∘ e) q := fun q => complex_analytic_iff_lem_4.1 fun j => complex_analytic_iff_lem_4.2 analyticAt_id (e j)
  exact AnalyticAt.comp (g := fun q => F q i) (h _ (map_mem_closure (continuous_iff_continuousAt.2 fun q => (a q).continuousAt) hq
    (Set.forall_mem_image.2 fun ζ m => ⟨_, s ζ m, rfl⟩)) i) (a q)

theorem aux_decl_351 (aux_sym_1524 : N.auxDef_11238) (aux_sym_1032 : N.auxDef_13518) {θ : aux_sym_3628 (g + r) → α → ℂ} {θ' : aux_sym_3583 B.D.n ℝ → α' → ℂ} {𝔊 h_step_50903} (h : aux_sym_2850 θ 𝔊) (h' : AuxNs399 θ' h_step_50903)
    {c₁ : ℝ} (hc : 0 < c₁) : aux_sym_1681 (aux_sym_2838 θ θ') {x : B.P r | x.1 ∈ 𝔊 ∧ x.2 ∈ h_step_50903 ∧ aux_sym_2832.auxDef_12497 c₁ x.1} := by
  obtain ⟨K, κ, _, Λ, A, c₀, 𝔉, c, F, h, s⟩ := h
  obtain ⟨K', κ', _, x₀, G, Z, A', h_step_26666, c', F', h', s'⟩ := h'
  obtain ⟨n, ν⟩ := aux_sym_344 B.aux_sym_10830
  obtain ⟨C, hC⟩ := ν.aux_sym_2926 c₁ hc
  obtain ⟨τ₀, t₀, -⟩ := B.aux_sym_10830.2.2.2.2.1.2.2 (AuxNs1064.aux_sym_3129 (D := B.aux_sym_9779))
  obtain ⟨b, aux_sym_3389, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ : ∃ b : ℝ, 0 ≤ b ∧ c ≤ b ∧ c' ≤ b ∧ C ≤ b ∧ ‖c₀‖ ≤ b :=
    ⟨max (max 0 c) (max (max c' C) ‖c₀‖), by simp, by simp, by simp, by simp, by simp⟩
  let f : (Fin (K + K') → ℂ) →ₗ[ℂ] _ := LinearMap.funLeft ℂ ℂ (Fin.castAdd K')
  let f' : (Fin (K + K') → ℂ) →ₗ[ℂ] _ := LinearMap.funLeft ℂ ℂ (Fin.natAdd K)
  refine ⟨K + K', κ ⊕ κ', inferInstance, fun ζ => (Λ (f ζ), aux_sym_283 (G (f' ζ)) x₀), Λ ∘ₗ f, aux_sym_5035 B.e (B.π τ₀) x₀,
    fun ζ => aux_sym_6869 ℂ B.e (B.aux_sym_9779.e2 (n (linearMapComplexDef_44 (Λ (f ζ)) - τ₀)), G (f' ζ)), linearMapDef_122 ℂ B.e ∘ₗ (n ∘ₗ linearMapComplexDef_44 ∘ₗ Λ ∘ₗ f).prod (Z ∘ₗ f'),
    aux_decl_561 (A ∘ₗ f) (A' ∘ₗ f'), fun ζ => A (f ζ) = c₀, {ζ | f ζ ∈ 𝔉 ∧ f' ζ ∈ h_step_26666 ∧ aux_sym_2832.auxDef_12497 c₁ (Λ (f ζ))}, b,
    fun q i => F (q ∘ Fin.castAdd K') i.1 * F' (q ∘ Fin.natAdd K) i.2, ⟨(aux_iff_lem_1557 B.aux_sym_10405 _ _).2 ⟨ν.mem _ t₀, h'.mem⟩, fun _ => rfl,
      ⟨fun ζ z => h.int.1 _ fun _ => z _, fun ζ z => aux_lem_18046 (P := (· ∈ (⊥ : Subring ℂ))) (ν.int _ ((h.aux_sym_4960 _).submatrix _)
        fun _ _ => h.int.1 _ (fun _ => z _) _ _) (h'.int.1 _ fun _ => z _), fun ζ z => Sum.rec (h.int.2 _ fun _ => z _)
          (h'.int.2 _ fun _ => z _)⟩, fun σ ζ p => ⟨complex_of_subalgebra_lem (aux_sym_9621.e2 ?_) (h'.pm _ _ _ fun _ => p _), κ, inferInstance,
      fun x k => A (f (ζ x)) k - c₀ k, fun k => sub_mem (of_linear_map_complex_lem_3 p (A ∘ₗ f) k) (aux_sym_9621.const c₀ k), fun x => by
        simp only [sub_eq_zero, funext_iff]⟩, fun ζ => complex_lem_355 B.aux_sym_10405 ((aux_sym_1524 _).1 _ (ν.nil _)) (h'.aut _), fun ζ t e => ?_,
      fun ζ m => ?_, fun ζ a m => ?_, fun q m i => mul_mem (mem_of_complex_lem_88 _ h.aux_sym_5420 (fun _ m => m.1) q m i.1)
        (mem_of_complex_lem_88 _ h'.aux_sym_5420 (fun _ m => m.2.1) q m i.2)⟩, fun x ⟨m, m', m''⟩ => ?_⟩
  · simp only [map_sub]
    exact fun k => sub_mem (of_linear_map_complex_lem_3 p (n ∘ₗ linearMapComplexDef_44 ∘ₗ Λ ∘ₗ f) k) (aux_sym_9621.const (n τ₀) k)
  · have e1 : A (f t) = 0 := funext fun k => congrFun e (.inl k)
    refine ⟨?_, fun u => by simp only [map_add, e1, add_zero]; exact u⟩
    change _ = B.E.e2 (aux_sym_5035 B.e (n (linearMapComplexDef_44 (Λ (f t)))) (Z (f' t))) * _
    rw [complex_eq_lem_179 B.aux_sym_10405, ← map_mul, Prod.mk_mul_mk, ← ν.add, ← h'.add _ _ (funext fun k => congrFun e (.inr k)), map_add, map_add,
      map_add, map_add, add_comm (linearMapComplexDef_44 _), add_sub_assoc]
  · obtain ⟨u1, aux_sym_8753⟩ := h.box _ m.1
    obtain ⟨v1, v2, v3, -⟩ := h'.box _ m.2.1
    refine ⟨Fin.addCases (fun j => ⟨(aux_sym_8753 j).1, (aux_sym_8753 j).2.trans aux_sym_8407⟩) fun j => ⟨(v1 j).1, (v1 j).2.trans aux_sym_6691⟩, Sum.rec
      (fun k => ((congrArg norm (congrFun u1 k)).trans_le (norm_le_pi_norm c₀ k)).trans aux_sym_9087) fun k => (v2 k).trans aux_sym_6691, ?_, u1⟩
    change ‖aux_sym_5035 B.e (n (linearMapComplexDef_44 (Λ (f ζ)))) (Z (f' ζ)) + (2 * I) • aux_sym_135 (aux_sym_5035 B.e _ _)‖ ≤ b
    rw [aux_eq_lem_7802, aux_eq_lem_10558, aux_eq_lem_7112]
    exact (pi_norm_le_iff_of_nonneg aux_sym_3389).2 (aux_lem_18046 (P := (‖·‖ ≤ b)) (fun i => (norm_le_pi_norm _ i).trans ((hC _ m.2.2.2.1).trans aux_sym_5404))
      fun i => (norm_le_pi_norm _ i).trans (v3.trans aux_sym_6691))
  · have p := complex_analytic_iff_lem_4.2 a
    have p1 := of_linear_map_complex_lem_3 p (auxDef_10998 ∘ₗ Λ ∘ₗ f)
    obtain ⟨d1, d2⟩ := AuxNs1064.aux_sym_8474 aux_sym_1524 h'.mem aux_sym_1032 (h'.pm _ _ _ (of_linear_map_complex_lem_3 p f')) (fun _ => h'.aut _) (h'.box _ m.2.1).2.2.2
    refine ⟨complex_analytic_iff_lem_4.1 (Sum.rec p1 (complex_analytic_iff_lem_4.2 d1)), ?_⟩
    filter_upwards [d2, (complex_analytic_iff_lem_4.1 (of_linear_map_complex_lem_3 p f')).continuousAt.eventually (h'.loc _ m.2.1), eventually_all.2 fun i =>
      Metric.tendsto_nhds.1 (AnalyticAt.continuousAt (p1 i)) _ (show 0 < c₁ * c₁ / (g + 1) by positivity)] with t d3 aux_sym_5663 aux_sym_6133
    have aux_sym_7310 : aux_sym_2832.aux_sym_358 (Λ (f (ζ t))) ∈ aux_sym_5808 g := ⟨(h.aux_sym_4960 _).submatrix _, aux_sym_9078.AuxNs20.complex_of_matrix_norm_lem (mul_pos hc hc) (aux_lem_12508 hc m.2.2.2.1)
      ((h.aux_sym_4960 _).submatrix _) fun i j => (dist_eq_norm _ _).symm.trans_lt (aux_sym_6133 (_, _))⟩
    obtain ⟨u, u0, u1⟩ := h.par (f (ζ t))
    obtain ⟨v, v0, v1⟩ := aux_sym_5663.2 _ d3
    refine ⟨⟨⟨h.aux_sym_4960 _, aux_sym_7310⟩, d3.1⟩, complex_lem_315 B.aux_sym_10405 (ν.tr _ t₀ _ aux_sym_7310) d3, ⟨u * v, mul_ne_zero u0 v0, funext fun i => ?_⟩, fun k e =>
      funext (Fin.addCases (congrFun (h.inj k (h.box _ m.1).1 (congrArg Prod.fst e))) (congrFun (aux_sym_5663.1 ?_)))⟩
    · rw [aux_sym_2838, u1, v1]
      exact mul_mul_mul_comm _ _ _ _
    · rw [← show aux_sym_283 _ _ = aux_sym_283 _ _ from congrArg Prod.snd e]
      exact d3
  · obtain ⟨ζ, z, e⟩ := s m
    obtain ⟨ζ', z', e'⟩ := s' m'
    have e1 : f (Fin.addCases ζ ζ') = ζ := funext fun j => by simp [f]
    have e2 : f' (Fin.addCases ζ ζ') = ζ' := funext fun j => by simp [f']
    exact ⟨Fin.addCases ζ ζ', ⟨e1.symm ▸ z, e2.symm ▸ z', by rwa [e1, e]⟩, by simp only [e1, e2]; exact Prod.ext e e'⟩
end AuxNs1671.N
