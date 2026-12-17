module

public import Proofs.Galois.GaloisNumberFieldDist10
public import Proofs.Metric.DistNnrealFinset15
public import Proofs.Galois.GaloisNumberFieldNnrealEq3
public import Proofs.Measure.MeasureIntegrableGalois
public import Proofs.Measure.MeasureFilterContinuousEq3
public import Proofs.Measure.MeasurableMeasureIntegralIff3
public import Proofs.Measure.MeasureFilterNnrealDefs2
public import Proofs.Measure.MeasureFilterDistEqZero4

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs1824

open aux_sym_4249 aux_sym_4249.aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field aux_sym_10207.AuxNs1824.aux_sym_223
open scoped NNReal NumberField

namespace IntegralGaloisNs

section Cone

variable {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X]

theorem dist_eq_lem_123 (x : X) : aux_sym_2804 x = dist 0 x := by
  have e := dist_eq_lem_127 (0 : X) x
  rw [aux_sym_3680] at e
  exact e.symm

theorem dist_le_lem_234 (x y : X) : aux_sym_2804 x ≤ aux_sym_2804 y + dist x y := by
  rw [dist_eq_lem_123, dist_eq_lem_123]
  linarith [dist_triangle (0 : X) y x, dist_comm x y]

theorem aux_le_lem_3726 (x y : X) : aux_sym_2804 (x ⊞₂ y) ≤ aux_sym_2804 x + aux_sym_2804 y := by
  have e := dist_lem_19 x y 0 0
  rw [aux_sym_3680, dist_comm (x ⊞₂ y), ← dist_eq_lem_123, dist_comm x, dist_comm y, ← dist_eq_lem_123,
    ← dist_eq_lem_123] at e
  exact e

end Cone

section h_step_47628

variable {𝔏 : Type*} [aux_sym_7861 𝔏] {X : Type*} [MetricSpace X] (S : AuxNs6320 𝔏 X)

theorem dist_le_lem_281 {n m : X} (hn : n ∈ S.Z) (hm : m ∈ S.Z) {y y' : aux_sym_6440 𝔏} (hy : auxDef_1821 y)
    (hy' : auxDef_1821 y') : |S.aux_sym_5421 n y m - S.aux_sym_5421 n y' m| ≤ dist y y' * dist m n := by
  have e := S.aux_sym_2541 m hm n hn y y' hy hy'
  have h1 : S.aux_sym_5421 n y m - S.aux_sym_5421 n y' m = (S.b y m - S.b y' m) - (S.b y n - S.b y' n) := by
    unfold AuxNs6320.aux_sym_5421; ring
  rw [h1]
  exact e

theorem dist_le_lem_212 {n m m' : X} (hm : m ∈ S.Z) (hm' : m' ∈ S.Z) {y : aux_sym_6440 𝔏} (hy : auxDef_1821 y) :
    |S.aux_sym_5421 n y m - S.aux_sym_5421 n y m'| ≤ aux_sym_2804 y * dist m m' := by
  have e := S.aux_sym_2541 m hm m' hm' y 0 hy aux_sym_6440.aux_sym_8397
  rw [S.aux_sym_4556 m hm, S.aux_sym_4556 m' hm'] at e
  have h1 : S.aux_sym_5421 n y m - S.aux_sym_5421 n y m' = (S.b y m - 0) - (S.b y m' - 0) := by
    unfold AuxNs6320.aux_sym_5421; ring
  rw [h1, dist_eq_lem_123, dist_comm 0 y]
  exact e

end h_step_47628

section Ext

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L}

theorem aux_eq_lem_3287 (g : aux_sym_4202 aux_sym_247) (x y : h.W.M.F) : g • (x ⊞₂ y) = g • x ⊞₂ g • y := by
  simp only [AuxStruct53.aux_eq_lem_22]
  exact h.W.aux_eq_lem_10995 g x y

theorem aux_eq_lem_9573 (g : aux_sym_4202 aux_sym_247) (x : h.W.M.F) : (g • x).aux_sym_181 = x.aux_sym_181 := by
  simp only [AuxStruct53.aux_eq_lem_22]
  exact h.W.aux_eq_lem_14757 g x

theorem dist_eq_lem_134 (g : aux_sym_4202 aux_sym_247) (x y : h.W.M.F) : dist (g • x) (g • y) = dist x y :=
  (h.W.aux_lem_11934 g).dist_eq x y

theorem aux_eq_zero_lem_1916 (g : aux_sym_4202 aux_sym_247) : g • (0 : h.W.M.F) = 0 := by
  rw [AuxStruct53.aux_eq_lem_22]
  exact h.W.aux_sym_4690 g

theorem aux_lem_32242 (g : aux_sym_4202 aux_sym_247) (x : h.W.M.F) : aux_sym_2804 (g • x) = aux_sym_2804 x := by
  rw [dist_eq_lem_123, dist_eq_lem_123]
  conv_lhs => rw [← aux_eq_zero_lem_1916 g]
  exact dist_eq_lem_134 g 0 x

theorem aux_lem_13566 (g : aux_sym_4202 aux_sym_247) {y : h.W.M.F} {R : ℝ} (hy : aux_sym_740 y R) : aux_sym_740 (g • y) R :=
  ⟨by rw [AuxStruct53.aux_eq_lem_22, h.W.aux_sym_4406, hy.1]; simp,
    fun a ha => by rw [AuxStruct53.aux_eq_lem_22, h.W.aux_sym_4406, hy.2 a ha]; simp⟩

theorem of_nnreal_finset_lem_11 {K : Finset aux_sym_247} {x : h.W.M.F} (hx : AuxNs6681 K x) (c : ℝ≥0) :
    AuxNs6681 K (c • x) := by
  intro g I' hg hd
  have e := hx g I' hg hd
  rw [AuxStruct53.aux_eq_lem_22] at e ⊢
  rw [AuxStruct53.eq_of_nnreal_lem_290, e]

theorem aux_eq_lem_9011 (g : aux_sym_4202 aux_sym_247) (x : h.W.M.F) : g • x.aux_sym_2728 = (g • x).aux_sym_2728 := by
  simp only [AuxStruct53.aux_eq_lem_22]
  unfold aux_sym_6440.aux_sym_2728
  rw [h.W.aux_eq_lem_2644, h.W.aux_eq_lem_14757]

theorem aux_eq_lem_6707 (g : aux_sym_4202 aux_sym_247) (S : h.W.M.Sub Unit) :
    g • aux_sym_6440.aux_sym_294 S = aux_sym_6440.aux_sym_294 ((h.W.act.hom g).app Unit S) := by
  rw [AuxStruct53.aux_eq_lem_22]
  exact aux_eq_lem_13055 (h.W.act.hom g) (h.W.fld_1840 g Unit) S

theorem aux_eq_lem_13250 (g : aux_sym_4202 aux_sym_247) (x : h.W.M.F) (a : ℝ) :
    g • (aux_sym_6440.aux_sym_294 (x.step a)).aux_sym_2728 = (aux_sym_6440.aux_sym_294 ((g • x).step a)).aux_sym_2728 := by
  rw [aux_eq_lem_9011, aux_eq_lem_6707, AuxStruct53.aux_eq_lem_22 _ g x, h.W.aux_sym_4406]

theorem of_finset_lem_14 {J : Finset aux_sym_247} {x : h.W.M.F} (hx : AuxNs6681 J x) (a : ℝ) :
    AuxNs6681 J (aux_sym_6440.aux_sym_294 (x.step a)).aux_sym_2728 := by
  intro g I' hg hd
  rw [aux_eq_lem_13250, hx g I' hg hd]

theorem aux_le_lem_8596 (S : h.W.M.Sub Unit) : aux_sym_2804 (aux_sym_6440.aux_sym_294 S).aux_sym_2728 ≤ 1 / 2 := by
  have hm : aux_sym_127 (h.W.M.Sub Unit) = 1 := h.W.mass
  have e1 := aux_sym_6440.aux_eq_lem_10909 hm (aux_sym_6440.aux_sym_294 S)
  have e2 : aux_sym_2804 (aux_sym_6440.aux_sym_294 S) ^ 2 = (aux_sym_6440.aux_sym_294 S).aux_sym_181 := by rw [aux_sym_6440.aux_eq_lem_10643, aux_sym_6440.aux_eq_lem_8348]
  have h0 := aux_sym_6881 (aux_sym_6440.aux_sym_294 S).aux_sym_2728
  nlinarith [sq_nonneg ((aux_sym_6440.aux_sym_294 S).aux_sym_181 - 1 / 2)]

theorem aux_lem_19667 : ∀ l : List h.W.M.F, (∀ z ∈ l, ∃ I : Finset aux_sym_247, AuxNs6681 I z) →
    ∃ J : Finset aux_sym_247, ∀ z ∈ l, AuxNs6681 J z
  | [], _ => ⟨∅, by simp⟩
  | a :: l, hl => by
    obtain ⟨I, hI⟩ := hl a (by simp)
    obtain ⟨J, aux_sym_5952⟩ := aux_lem_19667 l (fun z hz => hl z (by simp [hz]))
    refine ⟨I ∪ J, fun z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hI.mono Finset.subset_union_left
    · exact (aux_sym_5952 z hz).mono Finset.subset_union_right

theorem aux_eq_lem_1102 (x y : h.W.M.F) : (auxDef_8594 h).φ (x ⊞₂ y) = (auxDef_8594 h).φ x ⊞₂ (auxDef_8594 h).φ y :=
  aux_sym_3844.aux_sym_1736 (aux_decl_406 (aux_lem_7224 h)) (fun A => aux_lem_32529 (aux_lem_7224 h) Unit A) x y

theorem dist_eq_lem_19 (x y : h.W.M.F) : dist ((auxDef_8594 h).φ x) ((auxDef_8594 h).φ y) = dist x y :=
  (aux_sym_3844.aux_lem_16599 (aux_decl_406 (aux_lem_7224 h)) (fun A => aux_lem_32529 (aux_lem_7224 h) Unit A)).dist_eq x y

theorem aux_lem_9532 : (auxDef_8594 h).φ 0 = 0 :=
  aux_sym_3844.aux_eq_zero_lem_1355 (aux_decl_406 (aux_lem_7224 h)) (fun A => aux_lem_32529 (aux_lem_7224 h) Unit A)

theorem aux_eq_lem_15240 (x : h.W.M.F) : ((auxDef_8594 h).φ x).aux_sym_181 = x.aux_sym_181 := by
  have e := aux_sym_3844.aux_eq_lem_3425 (aux_decl_406 (aux_lem_7224 h)) (fun A => aux_lem_32529 (aux_lem_7224 h) Unit A) x
  unfold aux_sym_6440.aux_sym_181
  exact congrArg (fun μ => ∫ a, a ∂μ) e

theorem aux_eq_lem_5282 (x : h.W.M.F) : aux_sym_2804 ((auxDef_8594 h).φ x) = aux_sym_2804 x := by
  rw [dist_eq_lem_123, dist_eq_lem_123]
  conv_lhs => rw [← aux_lem_9532 (h := h)]
  exact dist_eq_lem_19 0 x

end Ext

section Block

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {p : aux_sym_360 L}

def aux_sym_5466 (h : AuxStruct6 L) : aux_sym_3844.AuxStruct247 (aux_sym_4202 aux_sym_247) h.W.M := ⟨h.W.act, h.W.fld_1840⟩

theorem aux_lem_10990 {Λ : (h.aux_sym_7739 p).T.toAuxStruct262.X} (σ : aux_sym_4202 aux_sym_247) (hσ : (h.aux_sym_2198 p).aux_decl_812 σ Λ = Λ)
    (Y X : h.W.M.F) :
    (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).aux_sym_5421 Λ (σ • Y) ((AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).R Λ (σ • X)) =
      (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).aux_sym_5421 Λ Y ((AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).R Λ X) := by
  have hR : (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).R Λ (σ • X) =
      (h.aux_sym_2198 p).aux_decl_812 σ ((AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).R Λ X) := by
    show aux_sym_7026 (h.aux_sym_7739 p) Λ (σ • X) = (h.aux_sym_2198 p).aux_decl_812 σ (aux_sym_7026 (h.aux_sym_7739 p) Λ X)
    rw [aux_eq_lem_12628 (h.aux_sym_7739 p) (h.aux_sym_2198 p) (aux_sym_5466 h) (h.aux_sym_8677 p) σ Λ X, hσ]
    rfl
  have hb : ∀ n, (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).b (σ • Y) ((h.aux_sym_2198 p).aux_decl_812 σ n) =
      (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).b Y n := fun n => AuxStruct6.aux_sym_1591 h p σ Y n
  have h_step_36294 : (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).b (σ • Y) Λ = (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).b Y Λ := by
    have e := hb Λ
    rwa [hσ] at e
  unfold AuxNs6320.aux_sym_5421
  rw [hR, hb, h_step_36294]

theorem aux_eq_lem_10826 (s : AuxNs343 h p) (Y X : h.W.M.F) :
    s.auxDef_274.b Y (s.auxDef_274.aux_sym_344 X) = (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).aux_sym_5421 s.aux_sym_283 ((auxDef_8594 h.toExt).φ Y)
      ((AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).R s.aux_sym_283 ((auxDef_8594 h.toExt).φ X)) := by
  have aux_sym_6589 : s.auxDef_274.aux_sym_10069 (s.auxDef_274.aux_sym_344 X) = 0 := by
    show s.auxDef_274.aux_sym_195.aux_sym_10069 (s.auxDef_274.aux_sym_195.fld_2693 X.aux_sym_2728) = 0
    have hm : aux_sym_127 (h.W.M.Sub Unit) = 1 := h.W.mass
    rw [aux_sym_9762.aux_eq_lem_679, aux_sym_6440.aux_eq_zero_lem_991 hm]
  rw [s.aux_eq_lem_13128 Y aux_sym_6589, s.aux_eq_lem_4694 X]
  rfl

theorem aux_eq_lem_7291 (s : AuxNs343 h p) (X : h.W.M.F) : s.auxDef_274.aux_sym_344 X = s.auxDef_274.aux_sym_344 X.aux_sym_2728 := by
  have hm : aux_sym_127 (h.W.M.Sub Unit) = 1 := h.W.mass
  show s.auxDef_274.aux_sym_195.fld_2693 X.aux_sym_2728 = s.auxDef_274.aux_sym_195.fld_2693 X.aux_sym_2728.aux_sym_2728
  rw [aux_sym_6440.aux_eq_lem_9342 hm]

end Block

end IntegralGaloisNs

namespace AuxNs5048

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {p : aux_sym_360 L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

theorem aux_sym_302 (U : AuxStruct10 h p ℓ A ρ o) (hρ : 1 ≤ ρ) {c : ℝ}
    (hc : (ρ + U.θ + U.r) ^ 2 / (2 * U.t) + 4 * U.ε +
      5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) + U.κ +
      (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) + 9 * U.θ * (ρ + U.θ + 1) ≤ c) :
    ∀ y u : h.W.M.F, (y, u) ∈ aux_decl_482 h.toExt ℓ o → ∀ z v : h.W.M.F, aux_sym_270 h.toExt ρ z →
      AuxNs2807 h.toExt {y} {z, v} → ∀ a : ℝ,
        U.s.auxDef_274.b (y ⊞₂ z) (U.s.auxDef_274.aux_sym_344 (aux_sym_6440.aux_sym_294 (v.step a))) ≤
          U.s.auxDef_274.b z (U.s.auxDef_274.aux_sym_344 (aux_sym_6440.aux_sym_294 (v.step a))) + c := by
  intro y u h_step_241 z v hz hap a
  obtain ⟨hy0, -, i, g, hyg, -⟩ := h_step_241
  obtain ⟨k, I, J, aux_sym_5952, -, hA, hB⟩ := aux_lem_31689 h.toExt hap g⁻¹ U.I₀
  obtain ⟨h_step_1474, -⟩ := hA y (by simp)
  have h_step_49685 : AuxNs6681 J (k • z) := hB z (by simp)
  have hkv : AuxNs6681 J (k • v) := hB v (by simp)
  have hm : aux_sym_127 (h.W.M.Sub Unit) = 1 := h.W.mass
  have h_step_22640 : 0 ≤ ρ := by linarith
  have h_step_54337 : 0 ≤ U.θ := U.fld_2680.le
  have h_step_55918 : ∀ Y X : h.W.M.F,
      U.s.auxDef_274.b (k • Y) (U.s.auxDef_274.aux_sym_344 (k • X)) = U.s.auxDef_274.b Y (U.s.auxDef_274.aux_sym_344 X) := fun Y X => by
    rw [aux_sym_10207.AuxNs2966.aux_sym_3378, aux_sym_10207.AuxNs2966.aux_sym_1591]
  rw [IntegralGaloisNs.aux_eq_lem_7291 U.s (aux_sym_6440.aux_sym_294 (v.step a)), ← h_step_55918 (y ⊞₂ z), ← h_step_55918 z,
    IntegralGaloisNs.aux_eq_lem_3287, IntegralGaloisNs.aux_eq_lem_13250, IntegralGaloisNs.aux_eq_lem_10826,
    IntegralGaloisNs.aux_eq_lem_10826, IntegralGaloisNs.aux_eq_lem_1102]
  have aux_sym_10234 : (k • z).aux_sym_181 = 0 := by rw [IntegralGaloisNs.aux_eq_lem_9573]; exact hz.1
  have aux_sym_3329 : AuxNs6681 J (aux_sym_6440.aux_sym_294 ((k • v).step a)).aux_sym_2728 := IntegralGaloisNs.of_finset_lem_14 hkv a
  have aux_sym_3954 : (aux_sym_6440.aux_sym_294 ((k • v).step a)).aux_sym_2728.aux_sym_181 = 0 := aux_sym_6440.aux_eq_zero_lem_991 hm _
  have h_step_46635 : aux_sym_2804 (aux_sym_6440.aux_sym_294 ((k • v).step a)).aux_sym_2728 ≤ 1 / 2 := IntegralGaloisNs.aux_le_lem_8596 _
  obtain ⟨z₂, h_step_39164, h_step_46052, h_step_12160, h_step_31997⟩ := aux_lem_29105 h.toExt aux_sym_10234 h_step_49685 U.fld_2680
  obtain ⟨w₂, h_step_23416, h_step_19764, h_step_25452, h_step_5509⟩ := aux_lem_29105 h.toExt aux_sym_3954 aux_sym_3329 U.fld_2680
  obtain ⟨J₀, hJ₀⟩ := IntegralGaloisNs.aux_lem_19667 U.s.aux_sym_9445
    (fun z hz => (U.s.aux_sym_3399 z hz).imp fun _ hI => hI.2)
  obtain ⟨σ, h_step_44857, h_step_37952, aux_sym_2506, h_step_54295, -, h_step_21542⟩ := finset_eq_lem_78 U.s J₀ hJ₀ aux_sym_5952.symm
  obtain ⟨aux_sym_5761, h_step_31856⟩ := (auxDef_8594 h.toExt).spec J
  have aux_sym_3399 : ∀ x : h.W.M.F, AuxNs6681 J x → auxDef_1821 x → auxDef_9217 x → aux_sym_2804 x ≤ ρ + U.θ →
      auxDef_1821 (σ • (auxDef_8594 h.toExt).φ x) ∧ auxDef_9217 (σ • (auxDef_8594 h.toExt).φ x) ∧
        aux_sym_2804 (σ • (auxDef_8594 h.toExt).φ x) ≤ ρ + U.θ ∧
        ∀ c : ℝ≥0, c * (ρ + U.θ) ≤ U.r' → c • (σ • (auxDef_8594 h.toExt).φ x) ∈ finsetDef_49 h.toExt U.r' := by
    intro x hxJ hxc hxb hxn
    obtain ⟨a, ha⟩ := hxb
    have aux_sym_822 : auxDef_1821 (σ • (auxDef_8594 h.toExt).φ x) := by
      show (σ • (auxDef_8594 h.toExt).φ x).aux_sym_181 = 0
      rw [IntegralGaloisNs.aux_eq_lem_9573, IntegralGaloisNs.aux_eq_lem_15240]
      exact hxc
    have aux_sym_3409 : aux_sym_740 (σ • (auxDef_8594 h.toExt).φ x) a := by
      refine IntegralGaloisNs.aux_lem_13566 σ ?_
      rw [h_step_31856 x hxJ]
      exact IntegralGaloisNs.aux_lem_13566 aux_sym_5761 ha
    have aux_sym_8270 : aux_sym_2804 (σ • (auxDef_8594 h.toExt).φ x) ≤ ρ + U.θ := by
      rw [IntegralGaloisNs.aux_lem_32242, IntegralGaloisNs.aux_eq_lem_5282]
      exact hxn
    refine ⟨aux_sym_822, ⟨a, aux_sym_3409⟩, aux_sym_8270, fun c hc => ⟨AuxNs6320.of_nnreal_lem_359 aux_sym_822 c, ⟨c * a, aux_sym_3409.smul c⟩, ?_, aux_sym_2506,
      h_step_54295, IntegralGaloisNs.of_nnreal_finset_lem_11 (h_step_21542 x hxJ) c⟩⟩
    rw [aux_sym_10020.aux_eq_lem_14871]
    exact (mul_le_mul_of_nonneg_left aux_sym_8270 c.2).trans hc
  have h_step_4816 : aux_sym_2804 z₂ ≤ ρ + U.θ := by
    linarith [IntegralGaloisNs.dist_le_lem_234 z₂ (k • z), IntegralGaloisNs.aux_lem_32242 k z, hz.2,
      dist_comm z₂ (k • z)]
  have h_step_7760 : aux_sym_2804 w₂ ≤ ρ + U.θ := by
    linarith [IntegralGaloisNs.dist_le_lem_234 w₂ (aux_sym_6440.aux_sym_294 ((k • v).step a)).aux_sym_2728,
      dist_comm w₂ (aux_sym_6440.aux_sym_294 ((k • v).step a)).aux_sym_2728]
  obtain ⟨h_step_23556, h_step_31788, h_step_17053, h_step_2801⟩ := aux_sym_3399 z₂ h_step_12160 h_step_39164 h_step_46052 h_step_4816
  obtain ⟨h_step_26928, -, h_step_42531, h_step_11295⟩ := aux_sym_3399 w₂ h_step_25452 h_step_23416 h_step_19764 h_step_7760
  have aux_sym_3753 : ((1 : ℝ≥0) : ℝ) * (ρ + U.θ) ≤ U.r' := by
    have h1 : (1 : ℝ) ≤ A := by exact_mod_cast U.aux_sym_10029
    rw [NNReal.coe_one, one_mul]
    nlinarith [U.aux_sym_4136]
  have hp : ((auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).1, (1 : ℝ≥0) • (0 : h.W.M.F)) ∈ U.aux_sym_7730 := by
    rw [one_smul]; exact (U.mem i).2.2.2
  have hst := AuxNs6320.AuxNs99.aux_sym_60 (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)) U.s.aux_lem_10371 U.aux_sym_940 U.aux_sym_5172 U.adm
    (ρ := ρ + U.θ) hp aux_sym_6440.aux_sym_8397 h_step_23556 h_step_31788 h_step_17053 h_step_26928 h_step_42531 (h_step_11295 1 aux_sym_3753) U.aux_sym_2130
    (h_step_2801 U.t U.aux_sym_3801) U.aux_sym_2272 U.fld_2906
  have h_step_12408 : (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).R U.s.aux_sym_283 ((1 : ℝ≥0) • (0 : h.W.M.F)) = U.s.aux_sym_283 := by
    rw [one_smul]; exact (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).aux_sym_8734 _ U.s.aux_lem_10371
  have hg0 : (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).aux_sym_5421 U.s.aux_sym_283 ((auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).1) U.s.aux_sym_283 = 0 := by
    unfold AuxNs6320.aux_sym_5421; ring
  rw [h_step_12408, hg0, one_smul, aux_sym_3680, NNReal.coe_one, one_mul] at hst
  have h_step_36081 : σ • (auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).1 = (auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).1 :=
    h_step_37952 _ (U.aux_sym_1635 i).1
  have e1 : (auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).1 ⊞₂ σ • (auxDef_8594 h.toExt).φ z₂ =
      σ • ((auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).1 ⊞₂ (auxDef_8594 h.toExt).φ z₂) := by
    rw [IntegralGaloisNs.aux_eq_lem_3287, h_step_36081]
  rw [e1, IntegralGaloisNs.aux_lem_10990 σ h_step_44857, IntegralGaloisNs.aux_lem_10990 σ h_step_44857] at hst

  have h_step_48838 : U.s.aux_sym_283 ∈ (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).Z := (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).fld_853 U.s.aux_lem_10371
  have h_step_42126 : ∀ {x x' : h.W.M.F}, auxDef_1821 x → auxDef_1821 x' → auxDef_1821 (x ⊞₂ x') := fun hx hx' => by
    unfold auxDef_1821 at *
    rw [aux_sym_6440.aux_eq_lem_2289, hx, hx', add_zero]
  have aux_sym_2139 : ∀ {x : h.W.M.F}, x.aux_sym_181 = 0 → auxDef_1821 ((auxDef_8594 h.toExt).φ x) := fun hx => by
    show ((auxDef_8594 h.toExt).φ _).aux_sym_181 = 0
    rw [IntegralGaloisNs.aux_eq_lem_15240]; exact hx
  have h_step_45253 : auxDef_1821 ((auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).1) := (U.aux_sym_5172.1 _ (U.mem i).1).1
  have h_step_48756 : auxDef_1821 ((auxDef_8594 h.toExt).φ (k • y)) := aux_sym_2139 (by rw [IntegralGaloisNs.aux_eq_lem_9573]; exact hy0)
  have h_step_33732 : auxDef_1821 ((auxDef_8594 h.toExt).φ (k • z)) := aux_sym_2139 aux_sym_10234
  have h_step_48934 : auxDef_1821 ((auxDef_8594 h.toExt).φ z₂) := aux_sym_2139 h_step_39164
  have h_step_51470 : auxDef_1821 ((auxDef_8594 h.toExt).φ (aux_sym_6440.aux_sym_294 ((k • v).step a)).aux_sym_2728) := aux_sym_2139 aux_sym_3954
  have h_step_38672 : auxDef_1821 ((auxDef_8594 h.toExt).φ w₂) := aux_sym_2139 h_step_23416
  have hM := (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).fld_336 _ U.s.aux_lem_10371 _ h_step_51470
  have hM₂ := (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).fld_336 _ U.s.aux_lem_10371 _ h_step_38672
  have aux_sym_1133 : dist ((AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).R U.s.aux_sym_283
      ((auxDef_8594 h.toExt).φ (aux_sym_6440.aux_sym_294 ((k • v).step a)).aux_sym_2728)) U.s.aux_sym_283 ≤ 1 / 2 := by
    rw [(AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).dist_fld_6 _ U.s.aux_lem_10371 _ h_step_51470, IntegralGaloisNs.aux_eq_lem_5282]
    exact h_step_46635
  have h_step_14811 : dist ((AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).R U.s.aux_sym_283 ((auxDef_8594 h.toExt).φ w₂)) U.s.aux_sym_283 ≤
      1 / 2 + U.θ := by
    rw [(AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).dist_fld_6 _ U.s.aux_lem_10371 _ h_step_38672, IntegralGaloisNs.aux_eq_lem_5282]
    linarith [IntegralGaloisNs.dist_le_lem_234 w₂ (aux_sym_6440.aux_sym_294 ((k • v).step a)).aux_sym_2728,
      dist_comm w₂ (aux_sym_6440.aux_sym_294 ((k • v).step a)).aux_sym_2728]
  have h_step_1946 : dist ((AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).R U.s.aux_sym_283
      ((auxDef_8594 h.toExt).φ (aux_sym_6440.aux_sym_294 ((k • v).step a)).aux_sym_2728))
      ((AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).R U.s.aux_sym_283 ((auxDef_8594 h.toExt).φ w₂)) ≤ U.θ :=
    ((AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).dist_fld_7 _ U.s.aux_lem_10371 _ _ h_step_51470 h_step_38672).trans
      (by rw [IntegralGaloisNs.dist_eq_lem_19]; exact h_step_5509)
  have aux_sym_5730 : dist ((auxDef_8594 h.toExt).φ (k • y)) ((auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).1) ≤ U.θ := by
    rw [IntegralGaloisNs.dist_eq_lem_19, h_step_1474, ← IntegralGaloisNs.dist_eq_lem_134 g, smul_inv_smul]
    have h1 : dist y (g • (ℓ i).1) ≤ o := hyg
    have h3 : dist (g • (ℓ i).1) (g • (U.aux_sym_3989 i).1) = dist (U.aux_sym_3989 i).1 (ℓ i).1 := by
      rw [IntegralGaloisNs.dist_eq_lem_134, dist_comm]
    linarith [dist_triangle y (g • (ℓ i).1) (g • (U.aux_sym_3989 i).1), (U.aux_sym_3679 i).1]
  have aux_sym_5989 : dist ((auxDef_8594 h.toExt).φ (k • z)) ((auxDef_8594 h.toExt).φ z₂) ≤ U.θ :=
    (IntegralGaloisNs.dist_eq_lem_19 _ _).trans_le h_step_31997
  have h_step_42792 : aux_sym_2804 ((auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).1) ≤ ρ := by
    rw [IntegralGaloisNs.aux_eq_lem_5282]; exact (U.norm_le i).1
  have h_step_51121 : aux_sym_2804 ((auxDef_8594 h.toExt).φ (k • z)) ≤ ρ := by
    rw [IntegralGaloisNs.aux_eq_lem_5282, IntegralGaloisNs.aux_lem_32242]; exact hz.2
  have h_step_50868 : aux_sym_2804 ((auxDef_8594 h.toExt).φ z₂) ≤ ρ + U.θ := (IntegralGaloisNs.aux_eq_lem_5282 _).trans_le h_step_4816
  have aux_sym_6198 := (IntegralGaloisNs.dist_le_lem_281 (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)) h_step_48838 hM (h_step_42126 h_step_48756 h_step_33732)
    (h_step_42126 h_step_45253 h_step_48934)).trans (mul_le_mul ((dist_lem_19 _ _ _ _).trans (add_le_add aux_sym_5730 aux_sym_5989)) aux_sym_1133
      dist_nonneg (by linarith))
  have aux_sym_6682 := (IntegralGaloisNs.dist_le_lem_212 (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)) (n := U.s.aux_sym_283) hM hM₂
    (h_step_42126 h_step_45253 h_step_48934)).trans (mul_le_mul ((IntegralGaloisNs.aux_le_lem_3726 _ _).trans (add_le_add h_step_42792 h_step_50868))
      h_step_1946 dist_nonneg (by linarith))
  have sc := (IntegralGaloisNs.dist_le_lem_281 (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)) h_step_48838 hM₂ h_step_48934 h_step_33732).trans
    (mul_le_mul ((dist_comm _ _).le.trans aux_sym_5989) h_step_14811 dist_nonneg h_step_54337)
  have sd := (IntegralGaloisNs.dist_le_lem_212 (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)) (n := U.s.aux_sym_283) hM₂ hM
    h_step_33732).trans (mul_le_mul h_step_51121 ((dist_comm _ _).le.trans h_step_1946) dist_nonneg h_step_22640)
  have key : (U.θ + U.θ) * (1 / 2) + (ρ + (ρ + U.θ)) * U.θ + U.θ * (1 / 2 + U.θ) + ρ * U.θ ≤
      9 * U.θ * (ρ + U.θ + 1) := by
    nlinarith [mul_nonneg h_step_54337 h_step_22640, mul_nonneg h_step_54337 h_step_54337]
  linarith [(abs_le.1 aux_sym_6198).1, (abs_le.1 aux_sym_6198).2, (abs_le.1 aux_sym_6682).1, (abs_le.1 aux_sym_6682).2, (abs_le.1 sc).1,
    (abs_le.1 sc).2, (abs_le.1 sd).1, (abs_le.1 sd).2]

end AuxNs5048
end aux_sym_10207.AuxNs1824
