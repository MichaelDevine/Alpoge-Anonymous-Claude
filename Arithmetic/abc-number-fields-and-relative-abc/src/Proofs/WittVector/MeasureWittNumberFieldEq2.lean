import Proofs.General.AuxLemmas1399
import Proofs.General.CardLe14

section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020
open aux_sym_5167.E (auxDef_263 aux_sym_10349 auxDef_1178)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387 AuxNs163)

namespace AuxNs5326

theorem lin_indep_lem_42 {K V σ B : Type} [Field K] [AddCommGroup V] [Module K V] [Finite σ]
    [DecidableEq σ] [Fintype B] {top bot : B → σ} (hsep : AuxNs163 top bot) (t : B → K) {v : σ → V}
    (aux_sym_6589 : LinearIndependent K v) :
    LinearIndependent K fun α => v α + ∑ β, if top β = α then t β • v (bot β) else 0 := by
  have := Fintype.ofFinite σ
  rw [Fintype.linearIndependent_iff] at aux_sym_6589 ⊢
  intro g hg
  set g' : σ → K := fun γ => g γ + ∑ β, if bot β = γ then g (top β) * t β else 0 with hg'
  have e1 : ∑ α, g α • (v α + ∑ β, if top β = α then t β • v (bot β) else 0) =
      ∑ α, g α • v α + ∑ β, g (top β) • t β • v (bot β) := by
    simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_ite, _root_.smul_zero]
    congr 1
    rw [Finset.sum_comm]
    simp
  have e2 : ∑ γ, g' γ • v γ = ∑ γ, g γ • v γ + ∑ β, g (top β) • t β • v (bot β) := by
    simp only [hg', add_smul, Finset.sum_add_distrib, Finset.sum_smul, ite_smul, _root_.zero_smul]
    congr 1
    rw [Finset.sum_comm]
    simp [mul_smul]
  have h0 := aux_sym_6589 g' (by rw [e2, ← e1, hg])
  have htop : ∀ β, g (top β) = 0 := by
    intro β
    have aux_sym_8036 : ∀ β', ¬bot β' = top β := fun β' h => hsep.2 β β' h.symm
    simpa [hg', aux_sym_8036] using h0 (top β)
  intro γ
  simpa [hg', htop] using h0 γ

theorem aux_eq_lem_7038 {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (hsep : AuxNs163 top bot) (c : B → R) (w : σ → 𝒜 → R) :
    auxDef_653 top bot (-c) (auxDef_653 top bot c w) = w := by
  funext α l
  have hb : ∀ β, auxDef_653 top bot c w (bot β) l = w (bot β) l := fun β => by
    simp [auxDef_653, hsep.2 _ β]
  simp only [auxDef_653] at hb ⊢
  simp only [hb, Pi.neg_apply]
  rw [add_assoc, ← Finset.sum_add_distrib, add_eq_left]
  exact Finset.sum_eq_zero fun β _ => by split_ifs <;> ring

theorem aux_lem_29548 {A : AuxStruct6} {𝒜 σ B : Type} [Finite σ] [DecidableEq σ] [Fintype B] (P : A.aux_sym_7730)
    {top bot : B → σ} (hsep : AuxNs163 top bot) (c : B → A.AuxStruct4) {w : σ → 𝒜 → A.AuxStruct4} (h : AuxNs6901 P w) :
    AuxNs6901 P (auxDef_653 top bot c w) := by
  unfold AuxNs6901 AuxNs564 at h ⊢
  convert lin_indep_lem_42 hsep (fun β => (P.2 (c β)).coeff 0) h using 1
  funext α l
  simp only [Matrix.of_apply, auxDef_653, map_add, map_sum, Finset.sum_apply, Pi.add_apply]
  rw [← WittVector.constantCoeff_apply, map_add, map_sum]
  simp only [apply_ite, map_mul, map_zero, WittVector.constantCoeff_apply, ite_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul]

theorem aux_iff_lem_2015 {A : AuxStruct6} {𝒜 σ B : Type} [Finite σ] [DecidableEq σ] [Fintype B]
    (P : A.aux_sym_7730) {top bot : B → σ} (hsep : AuxNs163 top bot) (c : B → A.AuxStruct4) (w : σ → 𝒜 → A.AuxStruct4) :
    AuxNs6901 P (auxDef_653 top bot c w) ↔ AuxNs6901 P w := by
  refine ⟨fun h => ?_, aux_lem_29548 P hsep c⟩
  simpa [aux_eq_lem_7038 hsep c w] using aux_lem_29548 P hsep (-c) h

theorem aux_lem_31859 {𝒜 : Type} {Z : 𝒜 → auxDef_263} {φ ψ : (𝒜 → ℤ) → 𝒜 → ℤ} {g : aux_sym_4202} {π : ℝ}
    (hoff : aux_sym_10349 (auxDef_1178 g Z) (aux_sym_387 φ Z) π) (hψ : ∀ v, ψ (φ v) = v) : aux_sym_10349 (auxDef_1178 g⁻¹ Z) (aux_sym_387 ψ Z) π := by
  let e : aux_sym_1797 ≃ᵐ aux_sym_1797 :=
    { toEquiv := g.1, measurable_toFun := measurable_lem_42 g, measurable_invFun := measurable_lem_42 g⁻¹ }
  have hP : aux_sym_7730.map e = aux_sym_7730 := aux_eq_lem_6480 g
  unfold aux_sym_10349 aux_sym_1256.aux_sym_297 at hoff ⊢
  refine le_trans (measureReal_mono (s₂ := e ⁻¹' {ω | ∃ α, auxDef_1178 g Z α ω ≠ aux_sym_387 φ Z α ω})
    fun ω hω => ?_) (le_of_eq_of_le ?_ hoff)
  · obtain ⟨β, hβ⟩ := hω
    by_contra hc
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_exists, not_not] at hc
    have aux_sym_6589 : (fun α => Z α ω) = φ fun α => Z α (g.1 ω) := funext fun α => by
      simpa [auxDef_1178, aux_sym_387, e] using hc α
    apply hβ
    change Z β (g.1 ω) = ψ (fun α => Z α ω) β
    rw [aux_sym_6589, hψ]
  · simp only [Measure.real]
    rw [← e.map_apply, hP]

theorem of_nnreal_lem_112 {A : AuxStruct6} {n : ℕ} (S : AuxNs218 A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {P : A.aux_sym_7730} {Z : 𝒜 → auxDef_263} {w : σ → 𝒜 → A.AuxStruct4} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e e' p p' : ℝ} (h : S.AuxNs4076 P Z w a y e p) (he : e ≤ e') (hp : p' ≤ p) :
    S.AuxNs4076 P Z w a y e' p' :=
  ⟨h.1, fun E hE => (h.2 E ⟨hE.1, hE.2.trans hp⟩).trans he⟩

theorem aux_lem_31952 {A : AuxStruct6} {n : ℕ} (S : AuxNs218 A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {P : A.aux_sym_7730} (hP : P ∈ S.W) (Z : 𝒜 → auxDef_263) {w : σ → 𝒜 → A.AuxStruct4} (hw : AuxNs6901 P w)
    (p : ℝ) : S.AuxNs4076 P Z w 0 0 0 p := by
  refine ⟨hw, fun E hE => ?_⟩
  have hξ := (S.cont P hP).aux_sym_5969.smul E (Matrix.of fun α l => P.2 (w α l)) 0 0 hE.1 hw
  have hr := AuxStruct6.eq_of_nnreal_lem_449 P (0 : ℝ≥0) (0 : A.M.F)
  rw [_root_.smul_zero] at hξ
  simp only [aux_sym_10020.zero_smul'] at hr hξ
  have aux_sym_2202 : S.aux_sym_283 w 0 P E = 0 := hξ
  rw [hr, aux_sym_2202, dist_self]

end AuxNs5326

open AuxNs5326 in
theorem aux_lem_3377 : auxDef_9299 := by
  intro aux_sym_1167 transfer point move aux_sym_1785 aux_sym_798 A n K hN 𝒜 σ _ _ _ _ Z w
  have hL := aux_sym_798 K hN
  have hM := aux_sym_1167 K.S
  have hπ : 0 < K.π := hN.aux_sym_10912.1
  have h_step_15434 : K.S.aux_sym_5341 ≤ K.μ := by
    have hQ : (1 : ℝ) ≤ (K.Q : ℝ) ^ 20 :=
      one_le_pow₀ (by exact_mod_cast (by linarith [hN.fld_374] : 1 ≤ K.Q))
    nlinarith [hN.aux_sym_5341.1, hN.aux_sym_5341.2.1]
  have hμ : 0 ≤ K.μ := hN.aux_sym_5341.1.trans h_step_15434
  have aux_sym_6778 : K.S.aux_sym_79 ≤ 1 := by
    have hQ : (1 : ℝ) ≤ (K.Q : ℝ) ^ 60 :=
      one_le_pow₀ (by exact_mod_cast (by linarith [hN.fld_374] : 1 ≤ K.Q))
    exact hN.tr.1.trans (div_le_one_of_le₀ hQ (by positivity))
  refine
    { mono := ?_, carry := ?_, back := ?_, box := ?_, smul := ?_, aux_sym_5339 := ?_, zero := ?_,
      aux_sym_4519 := ?_, aux_sym_1785 := ?_ }
  · intro a y e e' i i' c c' h he hi hc
    refine ⟨hL.mono c c' y h.1 hc, hM.mono h.2
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hμ) fun P _ hq => of_nnreal_lem_112 K.S hq he
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hπ.le)⟩
  · intro 𝒜' _ _ Z' φ w' g a y e i i' c hloc hoff aux_sym_3375 h
    refine ⟨(hL.mv g y h.1.1).2.2.1 c h.1, hM.mono h.2 le_rfl fun P hP hq => ?_⟩
    have h' := (move K.S P Z w a y e _ hP hq).carry Z' φ w' g _ hloc hoff aux_sym_3375
    have hc : ((i + i' : ℕ) : ℝ) * K.π - i' * K.π = i * K.π := by push_cast; ring
    rwa [hc] at h'
  · intro φ ψ w' g a y e i c hloc hoff hψ aux_sym_3375 h
    refine ⟨(hL.mv g⁻¹ y h.1.1).2.2.1 c h.1, hM.mono h.2 le_rfl fun P hP hq => ?_⟩
    have h' := (move K.S P Z w a y e _ hP hq).carry Z ψ w' g⁻¹ _ hloc (aux_lem_31859 hoff hψ) aux_sym_3375
    have hc : ((i + 1 : ℕ) : ℝ) * K.π - K.π = i * K.π := by push_cast; ring
    rwa [hc] at h'
  · intro a b y y' e e' i c c' h h' hcc
    have h_step_14821 : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by linarith [hN.fld_374]) (by norm_num)
    have hlo : K.S.AuxNs1402 y := hL.low c y h.1 ((Nat.le_add_right c c').trans (hcc.trans h_step_14821))
    have h_step_50089 : K.S.AuxNs1402 y' := hL.low c' y' h'.1 ((Nat.le_add_left c' c).trans (hcc.trans h_step_14821))
    refine ⟨hL.box c c' y y' h.1 h'.1 hcc, hM.mono (hM.and (hM.and h.2 h'.2)
      (transfer K.S y y' hlo h_step_50089).2.2) ?_ fun P hP hq => ?_⟩
    · push_cast
      linarith
    · exact of_nnreal_lem_112 K.S ((move K.S P Z w a y e _ hP hq.1.1).box b y' e' _ hq.1.2 hq.2.2.1)
        (by linarith) le_rfl
  · intro a y e i c N h
    refine ⟨hL.mono (N * c) ((N + 1) * c) _ (hL.smul N c y h.1)
      (Nat.mul_le_mul_right c (Nat.le_succ N)), hM.mono h.2 ?_ fun P hP hq => ?_⟩
    · refine mul_le_mul_of_nonneg_right ?_ hμ
      exact_mod_cast Nat.le_mul_of_pos_left c (Nat.succ_pos N)
    · have h' := (move K.S P Z w a y e _ hP hq).smul (N : ℝ≥0)
      rwa [NNReal.coe_natCast] at h'
  · intro a y e i hs h
    refine ⟨hL.aux_sym_5339 y hs, hM.mono h.2 le_rfl fun P hP hq => ?_⟩
    have h' := (move K.S P Z w a y e _ hP hq).smul (K.k : ℝ≥0)
    rwa [NNReal.coe_natCast] at h'
  · intro i hw
    refine ⟨hL.zero, ?_⟩
    have h0 := hM.of_forall (q := fun P => K.S.AuxNs4076 P Z w 0 0 0 (i * K.π))
      fun P hP => aux_lem_31952 K.S hP Z (hw P) _
    simpa [AuxNs218.AuxNs5071] using h0
  · intro B _ top bot c a y e i m hsep hc
    refine and_congr Iff.rfl ⟨fun h => hM.mono h le_rfl fun P hP hq => ?_,
      fun h => hM.mono h le_rfl fun P hP hq => ?_⟩
    · have hw : AuxNs6901 P w := (aux_iff_lem_2015 P hsep c w).1 hq.1
      refine ⟨hw, fun E hE => ?_⟩
      rw [← ((point K.S P w E hP hw hE.1).aux_sym_4519 top bot c hsep).2 a hc]
      exact hq.2 E hE
    · refine ⟨aux_lem_29548 P hsep c hq.1, fun E hE => ?_⟩
      rw [((point K.S P w E hP hq.1 hE.1).aux_sym_4519 top bot c hsep).2 a hc]
      exact hq.2 E hE
  · intro a y e i c h
    exact (aux_sym_1785 K.S Z).rep w a y e _ _ h.2

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028
open aux_sym_5167.E (auxDef_263 aux_sym_10349 auxDef_1178)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387)

namespace AuxNs4176

private theorem aux_lem_26631 {σ τ C : Type} (f : τ → σ)
    (Z : σ × C → auxDef_263) (p : ℝ) :
    aux_sym_10349 (auxDef_1178 1 (Z ∘ Prod.map f id)) (aux_sym_387 (fun v => v ∘ Prod.map f id) Z) ((0 : ℕ) * p) := by
  have h : ∀ ω, ¬∃ x, auxDef_1178 1 (Z ∘ Prod.map f id) x ω ≠ aux_sym_387 (fun v => v ∘ Prod.map f id) Z x ω := by
    rintro ω ⟨x, hx⟩
    refine hx ?_
    simp only [auxDef_1178, aux_sym_387, aux_sym_1256.aux_iff_lem_827.mpr (one_mem _)]
    rfl
  simp only [aux_sym_10349, Nat.cast_zero, zero_mul]
  exact (aux_sym_1256.aux_sym_1069.aux_eq_zero_lem_86 h).le

end AuxNs4176

theorem aux_lem_21672 : auxDef_2443 := by
  intro aux_sym_4862 aux_sym_7429 aux_sym_9045 aux_sym_9893 A n K hK σ _ _ _ τ _ _ _ f Z a b y e i c aux_sym_5944 hf hint hab
    aux_sym_6647 hrep
  have hrows := (aux_sym_9893 K).1 σ
  have hsub : K.aux_sym_8586 Z (K.aux_sym_6674 σ ∘ f) b y e i c := by
    have h := (aux_sym_9045 K hK (Z ∘ Prod.map f id) (K.aux_sym_6674 τ)).carry Z (fun v => v ∘ Prod.map f id)
      (K.aux_sym_6674 σ ∘ f) 1 b y e i 0 c (fun _ => aux_sym_5944 _) (AuxNs4176.aux_lem_26631 f Z _)
      (hrows.comp f hf hint) hrep
    rwa [one_smul] at h
  refine ⟨hsub.1, (aux_sym_4862 K.S).mono hsub.2 le_rfl fun P hP h_step_10557 => ⟨hrows.frame P, fun E hE => ?_⟩⟩
  rw [((aux_sym_7429 K.S P (K.aux_sym_6674 σ) E hP (hrows.frame P) hE.1).sub f a b hf hab aux_sym_6647).2]
  exact h_step_10557.2 E hE

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.E.AuxStruct286 (AuxNs163)
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

private theorem aux_lem_12605 {ι : Type} {dep : ι → ℕ} :
    AuxNs163 (fun β : aux_sym_788 dep => ((β, false) : AuxStruct196 dep)) fun β => (β, true) :=
  ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩

private theorem le_of_nnreal_lem_37 {ι : Type} {dep : ι → ℕ} {n : ℕ} (s t : aux_sym_788 dep → ℝ≥0)
    (ξ : ℝ≥0) (β : aux_sym_788 dep) (hst : s β ≤ t β) (l : ℕ) :
    aux_sym_5807 (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, false), j)) l ≤
      aux_sym_5807 (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, true), j)) l := by
  unfold aux_sym_5807
  have hmul : ξ * s β ≤ ξ * t β := by gcongr
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, G.wt, Bool.false_eq_true, ite_true, ite_false]
  split_ifs <;> simp [hmul]

theorem aux_lem_5865 : auxDef_836 := by
  intro h_step_26370 _ A n K hK ι _ _ dep F z z' s t ξ y e i m hst h
  have hfr : auxDef_5215 K dep z' = auxDef_653 (fun β : aux_sym_788 dep => ((β, false) : AuxStruct196 dep))
      (fun β => (β, true)) (fun β => K.val (z' (G.aux_sym_788.aux_sym_73 β)) - K.val (z (G.aux_sym_788.aux_sym_73 β)))
      (auxDef_5215 K dep z) := by
    funext α x
    rcases α with ⟨β, _ | _⟩
    · simp only [auxDef_5215, G.aux_sym_53, auxDef_653]
      simp
      ring
    · simp [auxDef_5215, G.aux_sym_53, auxDef_653]
  rw [hfr]
  refine ((h_step_26370 K hK F (auxDef_5215 K dep z)).aux_sym_4519 (fun β : aux_sym_788 dep => ((β, false) : AuxStruct196 dep))
    (fun β => (β, true)) _ _ y e i m aux_lem_12605 fun β => ?_).2 h
  rcases hst β with hle | heq
  · exact Or.inr (le_of_nnreal_lem_37 s t ξ β hle)
  · exact Or.inl (by rw [heq, sub_self])

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387 AuxNs163)

namespace AuxNs2765

variable {A : AuxStruct6} {n : ℕ}

theorem aux_sym_6756 {S : AuxNs218 A n} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {Z : 𝒜 → auxDef_263}
    {p p' : ℝ} (h : S.AuxStruct302 Z p) (hp : p ≤ p') : S.AuxStruct302 Z p' := fun P hP =>
  (h P hP).imp fun _ hE => ⟨hE.1, hE.2.trans hp⟩

theorem le_of_finset_lem_55 {r : ℕ} {x : ℝ} (hx : 0 ≤ x) (I : Finset (Fin r)) : 0 ≤ finsetCardDef x I := by
  have hI : (I.card : ℝ) ≤ r := by exact_mod_cast I.card_le_univ.trans (by simp)
  unfold finsetCardDef
  exact mul_nonneg (by positivity) (sub_nonneg.2 hI)

theorem finset_eq_lem_28 {r : ℕ} (x : ℝ) : finsetCardDef x (∅ : Finset (Fin r)) = 2 * x * r := by
  simp [finsetCardDef]

theorem card_eq_lem_2 (K : aux_sym_190 A n) (σ : Type) [Fintype σ] :
    Fintype.card (σ × K.C) = Fintype.card σ * 2 ^ K.r := by
  simp [Fintype.card_prod, Fintype.card_finset]

theorem exp_le_lem_90 {K : aux_sym_190 A n} (h : K.AuxNs2514) {c : ℝ} (hc : c ≤ (K.Q : ℝ) ^ 60 * 2 ^ K.r) :
    2 * c * Real.exp (n * K.S.aux_sym_8911 - K.aux_sym_10236) ≤ K.π / 4 := by
  have he := (Real.exp_pos (n * K.S.aux_sym_8911 - K.aux_sym_10236)).le
  have hQ : 8 * (K.Q : ℝ) ^ 60 ≤ (K.Q : ℝ) ^ 80 := by
    linarith [h.aux_le_lem_2126 (i := 60) (j := 80) (by norm_num), h.aux_lt_lem_883 60]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  calc 2 * c * Real.exp (n * K.S.aux_sym_8911 - K.aux_sym_10236) * 4 = 8 * c * Real.exp (n * K.S.aux_sym_8911 - K.aux_sym_10236) := by ring
    _ ≤ 8 * ((K.Q : ℝ) ^ 60 * 2 ^ K.r) * Real.exp (n * K.S.aux_sym_8911 - K.aux_sym_10236) := by gcongr
    _ = 8 * (K.Q : ℝ) ^ 60 * (2 ^ K.r * Real.exp (n * K.S.aux_sym_8911 - K.aux_sym_10236)) := by ring
    _ ≤ (K.Q : ℝ) ^ 80 * (2 ^ K.r * Real.exp (n * K.S.aux_sym_8911 - K.aux_sym_10236)) := by gcongr
    _ = (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.aux_sym_8911 - K.aux_sym_10236) := by ring
    _ ≤ K.π := h.aux_sym_10912.2

theorem exp_le_lem_294 {K : aux_sym_190 A n} (h : K.AuxNs2514) {c : ℝ} (hc : c ≤ (K.Q : ℝ) ^ 15 * 2 ^ K.r) :
    2 * c * Real.exp (-K.aux_sym_10236) ≤ K.π / (K.Q : ℝ) ^ 20 := by
  have hl : (0 : ℝ) ≤ n * K.S.aux_sym_8911 := mul_nonneg (Nat.cast_nonneg n) h.aux_sym_9445.2.1
  have he : Real.exp (-K.aux_sym_10236) ≤ Real.exp (n * K.S.aux_sym_8911 - K.aux_sym_10236) := Real.exp_le_exp.2 (by linarith)
  have he0 := (Real.exp_pos (-K.aux_sym_10236)).le
  have hQ : 2 * (K.Q : ℝ) ^ 35 ≤ (K.Q : ℝ) ^ 80 := by
    linarith [h.aux_le_lem_2126 (i := 35) (j := 80) (by norm_num), h.aux_lt_lem_883 35]
  rw [le_div_iff₀ (h.aux_lt_lem_883 20)]
  calc 2 * c * Real.exp (-K.aux_sym_10236) * (K.Q : ℝ) ^ 20
        ≤ 2 * ((K.Q : ℝ) ^ 15 * 2 ^ K.r) * Real.exp (n * K.S.aux_sym_8911 - K.aux_sym_10236) * (K.Q : ℝ) ^ 20 := by
          have := h.aux_lt_lem_883 20
          gcongr
    _ = 2 * (K.Q : ℝ) ^ 35 * (2 ^ K.r * Real.exp (n * K.S.aux_sym_8911 - K.aux_sym_10236)) := by ring
    _ ≤ (K.Q : ℝ) ^ 80 * (2 ^ K.r * Real.exp (n * K.S.aux_sym_8911 - K.aux_sym_10236)) := by gcongr
    _ = (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.aux_sym_8911 - K.aux_sym_10236) := by ring
    _ ≤ K.π := h.aux_sym_10912.2

theorem aux_le_lem_466 {K : aux_sym_190 A n} (h : K.AuxNs2514) : K.π / (K.Q : ℝ) ^ 20 ≤ K.π / 4 :=
  div_le_div_of_nonneg_left h.aux_sym_10912.1.le (by norm_num)
    (by linarith [h.aux_le_lem_2126 (i := 0) (j := 20) (by norm_num)])

end AuxNs2765

open AuxNs2765 in
theorem aux_lem_6012 : auxDef_2386 := by
  intro hB A n K hK
  have aux_sym_9871 : ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 → auxDef_263) (z : 𝒜 → ℝ) (i : ℕ),
      AuxNs6477 Z z 0 → (∀ α, K.aux_sym_10236 ≤ z α) → Fintype.card 𝒜 ≤ K.Q ^ 60 * 2 ^ K.r → 1 ≤ i →
        K.S.AuxStruct302 Z (i * K.π) ∧ K.S.AuxStruct302 Z (K.π / 4) := by
    intro 𝒜 _ _ Z z i aux_sym_5944 hz hc hi
    have hc' : (Fintype.card 𝒜 : ℝ) ≤ (K.Q : ℝ) ^ 60 * 2 ^ K.r := by exact_mod_cast hc
    have h4 := aux_sym_6756 ((hB Z z K.aux_sym_10236 aux_sym_5944).1 K.S hz) (exp_le_lem_90 hK hc')
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    refine ⟨aux_sym_6756 h4 ?_, h4⟩
    nlinarith [hK.aux_sym_10912.1]
  refine ⟨aux_sym_9871, ?_⟩
  intro σ _ _ Z z aux_sym_5944 hσ
  have hx := hK.aux_sym_9445.2.2.2.2.2
  have hcard : ((Fintype.card (σ × K.C) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 * 2 ^ K.r := by
    rw [card_eq_lem_2]
    push_cast
    gcongr
    exact_mod_cast hσ
  refine ⟨fun hz i hi => (aux_sym_9871 Z (K.aux_decl_311 z) i aux_sym_5944 (fun l => ?_) ?_ hi).1, ?_, ?_⟩
  · exact (hz l.1).trans (le_add_of_nonneg_right (le_of_finset_lem_55 hx l.2))
  · rw [card_eq_lem_2]
    exact Nat.mul_le_mul_right _
      (hσ.trans (Nat.pow_le_pow_right (by linarith [hK.fld_374]) (by norm_num)))
  · intro α γ u hαγ hu
    have h_step_32633 : ∀ l : σ × K.C,
        DependsOn (fun v : σ × K.C → ℤ => if l.1 = α then u * v (γ, l.2) else 0)
          {l : σ × K.C | l.1 = α}ᶜ := by
      intro l v w hvw
      by_cases hl : l.1 = α
      · simp only [hl, ite_true]
        rw [hvw (γ, l.2) (by simpa using fun h => hαγ h.symm)]
      · simp [hl]
    have aux_sym_6647 : ∀ (v : σ × K.C → ℤ), ∀ l ∉ {l : σ × K.C | l.1 = α},
        (if l.1 = α then u * v (γ, l.2) else 0) = 0 := fun _ _ hl => ite_eq_right hl
    have aux_sym_7917 : ∀ v : σ × K.C → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (K.aux_decl_311 z β)) → ∀ l : σ × K.C,
        |((if l.1 = α then u * v (γ, l.2) else 0 : ℤ) : ℝ)| ≤ Real.exp (K.aux_decl_311 z l - K.aux_sym_10236) := by
      intro v aux_sym_6589 l
      by_cases hl : l.1 = α
      · simp only [hl, ite_true]
        have hb := aux_sym_6589 (γ, l.2)
        calc |((u * v (γ, l.2) : ℤ) : ℝ)| = |(u : ℝ)| * |(v (γ, l.2) : ℝ)| := by
              push_cast; exact abs_mul _ _
          _ ≤ |(u : ℝ)| * Real.exp (K.aux_decl_311 z (γ, l.2)) := by gcongr
          _ = |(u : ℝ)| * Real.exp (z γ + K.aux_sym_10236) * Real.exp (finsetCardDef K.x l.2 - K.aux_sym_10236) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; simp only [aux_sym_190.aux_decl_311]; ring
          _ ≤ Real.exp (z α) * Real.exp (finsetCardDef K.x l.2 - K.aux_sym_10236) := by gcongr
          _ = Real.exp (K.aux_decl_311 z l - K.aux_sym_10236) := by
              rw [← Real.exp_add]; congr 1; simp only [aux_sym_190.aux_decl_311, hl]; ring
      · simpa [hl] using (Real.exp_pos _).le
    obtain ⟨g, hg⟩ := (hB Z (K.aux_decl_311 z) K.aux_sym_10236 aux_sym_5944).2 {l | l.1 = α}
      (fun v l => if l.1 = α then u * v (γ, l.2) else 0) h_step_32633 aux_sym_6647 aux_sym_7917
    refine ⟨g, ?_⟩
    have he : (fun v => v + fun l : σ × K.C => if l.1 = α then u * v (γ, l.2) else 0) =
        aux_sym_805 (auxDef_2226 α γ u) := by
      funext v ⟨a, I⟩
      by_cases hl : a = α
      · subst hl
        simp [aux_sym_805, auxDef_2226]
      · simp [aux_sym_805, auxDef_2226, hl]
    rw [he] at hg
    exact hg.trans (exp_le_lem_294 hK hcard)
  · intro B _ top bot c hs hc
    have hsum : ∀ (v : σ × K.C → ℤ) (l : σ × K.C) (β₀ : B), top β₀ = l.1 →
        (∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) = c β₀ l.2 * v (bot β₀, ∅) := by
      intro v l β₀ h₀
      rw [Finset.sum_eq_single β₀ (fun β _ hβ => ite_eq_right fun h => hβ (hs.1 (h.trans h₀.symm)))
        (by simp)]
      exact ite_eq_left h₀
    have hnone : ∀ (v : σ × K.C → ℤ) (l : σ × K.C), (¬∃ β, top β = l.1) →
        (∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) = 0 := fun v l h =>
      Finset.sum_eq_zero fun β _ => ite_eq_right fun hβ => h ⟨β, hβ⟩
    have h_step_32633 : ∀ l : σ × K.C, DependsOn (fun v : σ × K.C → ℤ =>
        ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0)
          {l : σ × K.C | ∃ β, top β = l.1}ᶜ := by
      intro l v w hvw
      refine Finset.sum_congr rfl fun β _ => ?_
      split_ifs
      · rw [hvw (bot β, ∅) (by simpa using fun β' => hs.2 β' β)]
      · rfl
    have aux_sym_7917 : ∀ v : σ × K.C → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (K.aux_decl_311 z β)) → ∀ l : σ × K.C,
        |((∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0 : ℤ) : ℝ)| ≤
          Real.exp (K.aux_decl_311 z l - K.aux_sym_10236) := by
      intro v aux_sym_6589 l
      by_cases hl : ∃ β, top β = l.1
      · obtain ⟨β₀, h₀⟩ := hl
        rw [hsum v l β₀ h₀]
        have hb := aux_sym_6589 (bot β₀, ∅)
        have hcb := hc β₀ l.2
        have hoff : finsetCardDef K.x (∅ : K.C) ≤ 2 * K.x * K.r + finsetCardDef K.x l.2 := by
          rw [finset_eq_lem_28]; linarith [le_of_finset_lem_55 hx l.2]
        calc |((c β₀ l.2 * v (bot β₀, ∅) : ℤ) : ℝ)|
              = |(c β₀ l.2 : ℝ)| * |(v (bot β₀, ∅) : ℝ)| := by push_cast; exact abs_mul _ _
          _ ≤ |(c β₀ l.2 : ℝ)| * Real.exp (K.aux_decl_311 z (bot β₀, ∅)) := by gcongr
          _ ≤ |(c β₀ l.2 : ℝ)| * Real.exp (z (bot β₀) + 2 * K.x * K.r + K.aux_sym_10236 +
                (finsetCardDef K.x l.2 - K.aux_sym_10236)) := by
              gcongr; simp only [aux_sym_190.aux_decl_311]; linarith
          _ = |(c β₀ l.2 : ℝ)| * Real.exp (z (bot β₀) + 2 * K.x * K.r + K.aux_sym_10236) *
                Real.exp (finsetCardDef K.x l.2 - K.aux_sym_10236) := by rw [Real.exp_add]; ring
          _ ≤ Real.exp (z (top β₀)) * Real.exp (finsetCardDef K.x l.2 - K.aux_sym_10236) := by gcongr
          _ = Real.exp (K.aux_decl_311 z l - K.aux_sym_10236) := by
              rw [← Real.exp_add]; congr 1; simp only [aux_sym_190.aux_decl_311, h₀]; ring
      · rw [hnone v l hl]; simpa using (Real.exp_pos _).le
    obtain ⟨g, hg⟩ := (hB Z (K.aux_decl_311 z) K.aux_sym_10236 aux_sym_5944).2 {l | ∃ β, top β = l.1}
      (fun v l => ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) h_step_32633
      (fun v l hl => hnone v l hl) aux_sym_7917
    exact ⟨g, hg.trans ((exp_le_lem_294 hK hcard).trans (aux_le_lem_466 hK))⟩

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end
