module

public import Proofs.Measure.MeasureFilterDist26
import Proofs.Measure.MeasureIntegrableIntegral91
import Proofs.Measure.MeasurableMeasureIntegral71
import Proofs.Measure.MeasureFilterEnnrealLt2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace aux_sym_6440
variable {L : Type*} [aux_sym_7861 L]
open aux_sym_10020

theorem aux_eq_lem_9201 (x y : aux_sym_6440 L) : x ⊞₂ y = aux_sym_39 x y := by
  have hx : dist (aux_sym_226 (1 / 2) (aux_sym_39 x y)) x = 1 / 2 * dist x y := by
    rw [dist_comm]; exact AuxNs6457.dist_eq_lem_28 x y
  have hy : dist (aux_sym_226 (1 / 2) (aux_sym_39 x y)) y = 1 / 2 * dist x y := by
    rw [aux_eq_lem_129, dist_comm, dist_comm x y]; exact AuxNs6457.dist_eq_lem_28 y x
  have h := AuxNs355.dist_le_lem_113 x y (aux_sym_226 (1 / 2) (aux_sym_39 x y))
  rw [hx, hy] at h
  have hm : AuxNs355.mid x y = aux_sym_226 (1 / 2) (aux_sym_39 x y) :=
    (dist_eq_zero.1 (by
      nlinarith [dist_nonneg (x := aux_sym_226 (1 / 2) (aux_sym_39 x y)) (y := AuxNs355.mid x y)])).symm
  change (2 : ℝ≥0) • AuxNs355.mid x y = aux_sym_39 x y
  rw [hm, aux_eq_lem_22, ← aux_eq_lem_6447]
  norm_num [aux_eq_lem_15952]

theorem aux_lem_27740 (x y : aux_sym_6440 L) (c : ℝ) : (x ⊞₂ y).step c =
    ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := by
  rw [aux_eq_lem_9201, aux_eq_lem_6176]

theorem aux_sym_4277 (x y : aux_sym_6440 L) : aux_sym_6129 x y = ∫ p, p.1 * p.2 ∂aux_decl_825 x y := by
  show (dist x (const 0) ^ 2 + dist y (const 0) ^ 2 - dist x y ^ 2) / 2 = aux_sym_7623 x y
  rw [AuxNs6457.dist_eq_lem_105, AuxNs6457.dist_eq_lem_105, AuxNs6457.dist_eq_lem_85]
  ring

theorem aux_eq_lem_12986 (x y : aux_sym_6440 L) : (x ⊞₂ y).aux_decl_3 = (aux_decl_825 x y).map fun p => p.1 + p.2 := by
  rw [aux_eq_lem_9201]; exact aux_lem_28969 x y

theorem aux_le_lem_9966 (deg : L → ℝ) (h0 : deg ⊥ = 0)
    (sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b))
    {x y : aux_sym_6440 L} (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) :
    integralDef_6 deg x + integralDef_6 deg y ≤ integralDef_6 deg (x ⊞₂ y) := by
  rw [aux_eq_lem_9201]
  exact aux_le_lem_6268 deg ⊤ h0 (fun a _ b _ => sup a b) hx hy (fun _ => trivial) (fun _ => trivial)

theorem of_nnreal_lem_366 (A : ℝ≥0) : LipschitzWith 1 (aux_decl_133 A : aux_sym_6440 L → aux_sym_6440 L) := AuxNs6457.of_nnreal_lem_366 A

theorem integral_dist_eq_of_nnreal_lem (A : ℝ≥0) (x : aux_sym_6440 L) :
    dist x (x.aux_decl_133 A) ^ 2 = ∫ a, (max (|a| - A) 0) ^ 2 ∂x.aux_decl_3 :=
  AuxNs6457.integral_dist_eq_of_nnreal_lem A x

theorem dist_le_lem_299 {δ θ : ℝ} (hδ : 0 < δ) (x : aux_sym_6440 L) : dist x (x.aux_decl_82 δ θ hδ) ≤ δ * √(aux_sym_127 L) :=
  AuxNs6457.dist_le_lem_299 hδ x

theorem aux_le_lem_3885 (deg : L → ℝ) (P : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ P, ∀ b ∈ P, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : aux_sym_6440 L}
    (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) (hx' : ∀ a, x.step a ∈ P)
    (hy' : ∀ a, y.step a ∈ P) :
    integralDef_6 deg x + integralDef_6 deg y ≤ integralDef_6 deg (x ⊞₂ y) ∧ ∀ a, (x ⊞₂ y).step a ∈ P := by
  rw [aux_eq_lem_9201]
  exact ⟨aux_le_lem_6268 deg P h0 sup hx hy hx' hy', aux_mem_lem_1750 hx hx' hy'⟩

theorem aux_lem_19508 {x x' y y' : aux_sym_6440 L} (h : x ≤ x') (h' : y ≤ y') : x ⊞₂ y ≤ x' ⊞₂ y' := by
  rw [aux_eq_lem_9201, aux_eq_lem_9201]
  intro c
  rw [aux_eq_lem_6176, aux_eq_lem_6176]
  exact iInf₂_mono fun c' _ => iSup_mono fun a => inf_le_inf (h a) (h' _)

theorem aux_eq_lem_11724 (x y : aux_sym_6440 L) : aux_decl_825 x (x ⊞₂ y) = (aux_decl_825 x y).map fun p => (p.1, p.1 + p.2) := by
  rw [aux_eq_lem_9201]; exact aux_lem_26793 x y

theorem aux_eq_lem_14433 (x y : aux_sym_6440 L) (c : ℝ) : x.aux_sym_366 c ⊞₂ y = (x ⊞₂ y).aux_sym_366 c := by
  rw [aux_eq_lem_9201, aux_eq_lem_9201]
  refine aux_sym_6440.ext (funext fun d => ?_)
  simp only [aux_sym_3903, aux_eq_lem_6176]
  apply le_antisymm
  · refine le_iInf₂ fun e he => iInf₂_le_of_le (e + c) (by simp at he ⊢; linarith) ?_
    exact iSup_le fun a => le_iSup_of_le (a - c) (le_of_eq (by congr 2; ring))
  · refine le_iInf₂ fun e he => iInf₂_le_of_le (e - c) (by simp at he ⊢; linarith) ?_
    exact iSup_le fun a => le_iSup_of_le (a + c) (le_of_eq (by congr 2 <;> ring))

theorem aux_eq_lem_10516 (x : aux_sym_6440 L) (c : ℝ) : x ⊞₂ const c = x.aux_sym_366 c := by
  have hc : (const c : aux_sym_6440 L) = (const 0 : aux_sym_6440 L).aux_sym_366 c :=
    aux_sym_6440.ext (funext fun a => by simp only [aux_sym_3903, aux_sym_7735, sub_nonpos])
  rw [hc, aux_sym_7494, aux_eq_lem_14433, ← aux_eq_lem_274, aux_sym_3680]

theorem aux_eq_lem_174 (h : AuxNs1460 id) (x : aux_sym_6440 L) : comp id h x = x := by
  refine aux_sym_6440.ext (funext fun a => ?_)
  rw [aux_sym_9987]
  exact le_antisymm (iSup₂_le fun b hb => x.anti hb) (le_iSup₂_of_le a (le_refl a) le_rfl)

theorem eq_of_nnreal_lem_81 (t : ℝ≥0) (h : AuxNs1460 fun a => t * a) (x : aux_sym_6440 L) : t • x = comp _ h x := by
  refine aux_sym_6440.ext (funext fun a => ?_)
  rw [aux_eq_lem_22, aux_lem_33349, aux_sym_9987]
  split_ifs with ht
  · subst ht
    rw [aux_sym_7735]
    split_ifs with ha <;> simp [ha, x.top]
  · have htp : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    apply le_antisymm
    · exact le_iSup₂_of_le (a / t) (show a ≤ t * (a / t) by rw [mul_div_cancel₀ _ htp.ne'])
        le_rfl
    · refine iSup₂_le fun b hb => x.anti ?_
      have hb : a ≤ t * b := hb
      exact (div_le_iff₀ htp).2 (by linarith)

theorem eq_of_nnreal_lem_430 (A : ℝ≥0) (h : AuxNs1460 fun a => max (-A) (min A a)) (x : aux_sym_6440 L) :
    aux_decl_133 A x = comp _ h x := by
  refine aux_sym_6440.ext (funext fun a => ?_)
  rw [aux_sym_7525, aux_sym_9987]
  split_ifs with h1 h2
  · refine (eq_top_iff.2 ?_).symm
    rw [← x.top]
    exact iSup_le fun b => le_iSup₂_of_le b (show a ≤ max _ _ from le_max_of_le_left h1) le_rfl
  · refine le_antisymm (le_iSup₂_of_le a (show a ≤ max _ _ from le_max_of_le_right
      (le_min h2 le_rfl)) le_rfl) (iSup₂_le fun b (hb : a ≤ max (-(A : ℝ)) (min A b)) => ?_)
    exact x.anti (((le_max_iff.1 hb).resolve_left h1).trans (min_le_right _ _))
  · refine (eq_bot_iff.2 (iSup₂_le fun b (hb : a ≤ max (-(A : ℝ)) (min A b)) => ?_)).symm
    exact absurd hb (not_le.2 (max_lt (not_le.1 h1) ((min_le_left _ _).trans_lt (not_le.1 h2))))

theorem integral_dist_eq_lem_7 (φ ψ : ℝ → ℝ) (hφ : AuxNs1460 φ) (hψ : AuxNs1460 ψ) (x : aux_sym_6440 L) :
    dist (comp φ hφ x) (comp ψ hψ x) ^ 2 = ∫ a, (φ a - ψ a) ^ 2 ∂x.aux_decl_3 :=
  AuxNs6457.integral_dist_eq_lem_7 φ ψ hφ hψ x

theorem of_nnreal_lem_489 {φ : ℝ → ℝ} (h : AuxNs1460 φ) {K : ℝ≥0} (hK : LipschitzWith K φ) :
    LipschitzWith K (comp φ h : aux_sym_6440 L → aux_sym_6440 L) := AuxNs6457.of_nnreal_lem_489 h hK

theorem tendsto_nhds_lem_256 (x : aux_sym_6440 L) : Tendsto (fun A : ℝ≥0 => aux_decl_133 A x) atTop (𝓝 x) :=
  AuxNs6457.tendsto_nhds_lem_256 x

theorem dist_le_lem_143 {x y : aux_sym_6440 L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : x ≤ y.aux_sym_366 δ)
    (h₂ : y ≤ x.aux_sym_366 δ) :
    dist x y ≤ δ * √(aux_sym_127 L) := AuxNs6457.dist_le_lem_143 hδ h₁ h₂

theorem aux_sym_320 : IsClosed {p : aux_sym_6440 L × aux_sym_6440 L | p.1 ≤ p.2} := AuxNs6457.aux_sym_320

theorem aux_mem_lem_1457 {S : Set L} (hS : AuxStruct315.aux_decl_224 S ⊆ S) :
    IsClosed {x : aux_sym_6440 L | ∀ a, x.step a ∈ S} :=
  AuxNs6457.aux_mem_lem_1457 hS

private theorem aux_lem_8687 {φ ψ : ℝ → ℝ} (hφ : AuxNs1460 φ) (hψ : AuxNs1460 ψ) : AuxNs1460 (φ + ψ) := by
  obtain ⟨C, hC⟩ := hφ.aux_sym_1741
  obtain ⟨D, hD⟩ := hψ.aux_sym_1741
  exact ⟨hφ.mono.add hψ.mono, C + D, fun a => by
    simp only [Pi.add_apply]; nlinarith [abs_add_le (φ a) (ψ a), hC a, hD a]⟩

private theorem aux_le_lem_2367 {φ : ℝ → ℝ} {C : ℝ} (hC : ∀ a, |φ a| ≤ C * (1 + |a|)) :
    0 ≤ C := (abs_nonneg _).trans (by simpa using hC 0)

private theorem aux_lem_25879 {φ k : ℝ → ℝ} (hφ : AuxNs1460 φ) (hk : AuxNs1460 k) : AuxNs1460 (φ ∘ k) := by
  obtain ⟨C, hC⟩ := hφ.aux_sym_1741
  obtain ⟨D, hD⟩ := hk.aux_sym_1741
  have aux_sym_9176 := aux_le_lem_2367 hC
  refine ⟨hφ.mono.comp hk.mono, C * (1 + D), fun a => (hC (k a)).trans ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left (hD a) aux_sym_9176, mul_nonneg aux_sym_9176 (abs_nonneg a)]

private theorem aux_lem_25241 {e : ℝ} (he : 0 ≤ e) : AuxNs1460 fun t : ℝ => e * t :=
  ⟨fun _ _ h => mul_le_mul_of_nonneg_left h he, e, fun a => by
    rw [abs_mul, abs_of_nonneg he]; nlinarith [abs_nonneg a]⟩

private theorem aux_eq_lem_14388 {F : ℝ → ℝ} (hF : AuxNs1460 F) {e : ℝ} (he : 0 < e) :
    ∃ k : ℝ → ℝ, AuxNs1460 k ∧ ∀ t, k (F t + e * t) = t := by
  have hs : StrictMono fun t => F t + e * t :=
    hF.mono.add_strictMono (strictMono_mul_left_of_pos he)
  let S : ℝ → Set ℝ := fun s => {t | F t + e * t ≤ s}
  have hlo : ∀ s, min 0 ((s - F 0) / e) ∈ S s := fun s => by
    have h2 := mul_le_mul_of_nonneg_left (min_le_right 0 ((s - F 0) / e)) he.le
    rw [mul_div_cancel₀ _ he.ne'] at h2
    exact show F _ + e * _ ≤ s by linarith [hF.mono (min_le_left 0 ((s - F 0) / e))]
  have aux_sym_10764 : ∀ s, ∀ t ∈ S s, t ≤ max 0 ((s - F 0) / e) := fun s t (ht : F t + e * t ≤ s) => by
    rcases le_or_gt t 0 with h0 | h0
    · exact h0.trans (le_max_left _ _)
    · exact le_max_of_le_right (by rw [le_div_iff₀ he]; linarith [hF.mono h0.le])
  have hbdd : ∀ s, BddAbove (S s) := fun s => ⟨_, aux_sym_10764 s⟩
  refine ⟨fun s => sSup (S s), ⟨fun s s' hss => csSup_le_csSup (hbdd s') ⟨_, hlo s⟩
    fun t ht => le_trans (show F t + e * t ≤ s from ht) hss, (1 + |F 0|) / e, fun s => ?_⟩,
    fun t => ?_⟩
  · show |sSup (S s)| ≤ _
    have h1 := le_csSup (hbdd s) (hlo s)
    have h2 := csSup_le ⟨_, hlo s⟩ (aux_sym_10764 s)
    have hq : |(s - F 0) / e| ≤ (1 + |F 0|) / e * (1 + |s|) := by
      rw [abs_div, abs_of_pos he, div_mul_eq_mul_div, div_le_div_iff_of_pos_right he]
      have := abs_sub s (F 0)
      nlinarith [abs_nonneg s, abs_nonneg (F 0)]
    have hK : 0 ≤ (1 + |F 0|) / e * (1 + |s|) := by positivity
    obtain ⟨aux_sym_1386, aux_sym_5010⟩ := abs_le.1 hq
    exact abs_le.2 ⟨le_trans (le_min (by linarith) aux_sym_1386) h1, h2.trans (max_le hK aux_sym_5010)⟩
  · show sSup (S (F t + e * t)) = t
    rw [show S (F t + e * t) = Set.Iic t from Set.ext fun _ => hs.le_iff_le, csSup_Iic]

private theorem aux_eq_lem_8376 {φ φ' : ℝ → ℝ} {h : AuxNs1460 φ} {h' : AuxNs1460 φ'} (e : φ = φ') (V : aux_sym_6440 L) :
    comp φ h V = comp φ' h' V := by
  subst e; rfl

private theorem aux_lem_23827 {f g : ℝ → ℝ} (hf : AuxNs1460 f) (hg : AuxNs1460 g) (hgf : AuxNs1460 (g ∘ f)) (V : aux_sym_6440 L) :
    comp g hg (comp f hf V) = comp (g ∘ f) hgf V := by
  refine aux_sym_6440.ext (funext fun a => ?_)
  simp only [aux_sym_9987]
  apply le_antisymm
  · refine iSup₂_le fun b hb => iSup₂_le fun c hc => le_iSup₂_of_le c ?_ le_rfl
    exact (show a ≤ g (f c) from (show a ≤ g b from hb).trans (hg.mono (show b ≤ f c from hc)))
  · exact iSup₂_le fun c hc => le_iSup₂_of_le (f c) (show a ≤ g (f c) from hc)
      (le_iSup₂_of_le c (show f c ≤ f c from le_rfl) le_rfl)

private theorem integrable_integral_eq_lem_10 (V z : aux_sym_6440 L) {f : ℝ → ℝ} (hf : AuxNs1460 f) :
    Integrable (fun p : ℝ × ℝ => f p.1 * p.2) (aux_decl_825 V z) ∧
      aux_sym_6129 (comp f hf V) z = ∫ p, f p.1 * p.2 ∂aux_decl_825 V z := by
  have hl : aux_decl_825 (comp f hf V) z = (aux_decl_825 V z).map fun p => (f p.1, p.2) := by
    conv_lhs => rw [← aux_eq_lem_174 AuxNs6457.aux_lem_14963 z]
    rw [aux_eq_lem_11156]; rfl
  have := hf.mono.measurable
  have hm : AEMeasurable (fun p : ℝ × ℝ => (f p.1, p.2)) (aux_decl_825 V z) := by fun_prop
  have hg : AEStronglyMeasurable (fun p : ℝ × ℝ => p.1 * p.2)
      ((aux_decl_825 V z).map fun p => (f p.1, p.2)) := by fun_prop
  have hi := AuxNs6457.aux_sym_75 (comp f hf V) z
  rw [hl] at hi
  refine ⟨(integrable_map_measure hg hm).1 hi, ?_⟩
  rw [aux_sym_4277, hl, integral_map hm hg]

private theorem aux_eq_lem_2111 (V z : aux_sym_6440 L) {φ ψ : ℝ → ℝ} (hφ : AuxNs1460 φ) (hψ : AuxNs1460 ψ)
    (h : AuxNs1460 (φ + ψ)) :
    aux_sym_6129 (comp φ hφ V) z + aux_sym_6129 (comp ψ hψ V) z = aux_sym_6129 (comp (φ + ψ) h V) z := by
  obtain ⟨aux_sym_7635, e1⟩ := integrable_integral_eq_lem_10 V z hφ
  obtain ⟨aux_sym_4725, e2⟩ := integrable_integral_eq_lem_10 V z hψ
  rw [e1, e2, (integrable_integral_eq_lem_10 V z h).2, ← integral_add aux_sym_7635 aux_sym_4725]
  congr 1; ext p; simp only [Pi.add_apply]; ring

theorem aux_eq_lem_10158 (φ ψ : ℝ → ℝ) (hφ : AuxNs1460 φ) (hψ : AuxNs1460 ψ) (h : AuxNs1460 (φ + ψ)) (x : aux_sym_6440 L) :
    comp φ hφ x ⊞₂ comp ψ hψ x = comp (φ + ψ) h x := by
  set a := comp φ hφ x
  set b := comp ψ hψ x
  set w := comp (φ + ψ) h x
  have hw : aux_sym_6129 a w + aux_sym_6129 b w = aux_sym_6129 w w := aux_eq_lem_2111 x w hφ hψ h
  have ha : aux_sym_6129 a a + aux_sym_6129 b a = aux_sym_6129 w a := aux_eq_lem_2111 x a hφ hψ h
  have hb : aux_sym_6129 a b + aux_sym_6129 b b = aux_sym_6129 w b := aux_eq_lem_2111 x b hφ hψ h
  have := aux_sym_2604 a; have := aux_sym_2604 b; have := aux_sym_2604 w; have := aux_eq_lem_15214 a b
  have := aux_sym_876 a w; have := aux_sym_876 b w; have := aux_sym_876 b a
  have e : aux_sym_2804 (a ⊞₂ b) ^ 2 = aux_sym_2804 w ^ 2 := by linarith
  refine (aux_eq_lem_16131 ?_ ?_).symm
  · nlinarith [aux_sym_6881 w, aux_sym_6881 (a ⊞₂ b)]
  · linarith

private theorem integral_eq_of_measurable_lem (V x : aux_sym_6440 L) {G : ℝ → ℝ} (hG : Measurable G) :
    ∫ p, G p.1 ∂aux_decl_825 V x = ∫ p, G p.1 ∂aux_decl_825 V V := by
  have h0 : AuxNs1460 fun _ : ℝ => (0 : ℝ) := ⟨monotone_const, 0, fun a => by simp⟩
  have key : ∀ y : aux_sym_6440 L, ∫ p, G p.1 ∂aux_decl_825 V y = ∫ p, G p.1 ∂aux_decl_825 V (comp _ h0 V) := by
    intro y
    have hz : comp _ h0 y = comp _ h0 V := aux_sym_6440.ext (funext fun a => by
      rw [aux_sym_9987, aux_sym_9987]; by_cases ha : a ≤ 0 <;> simp [ha, y.top, V.top])
    have hl : aux_decl_825 V (comp _ h0 y) = (aux_decl_825 V y).map fun p => (p.1, 0) := by
      conv_lhs => rw [← aux_eq_lem_174 AuxNs6457.aux_lem_14963 V]
      rw [aux_eq_lem_11156]; rfl
    rw [← hz, hl,
      integral_map (by fun_prop) (by exact (hG.comp measurable_fst).aestronglyMeasurable)]
  exact (key x).trans (key V).symm

private theorem aux_eq_lem_1929 (W x : aux_sym_6440 L) {g : ℝ → ℝ} (hg : AuxNs1460 g) :
    aux_sym_6129 (comp g hg W) (W ⊞₂ x) = aux_sym_6129 (comp g hg W) W + aux_sym_6129 (comp g hg W) x := by
  have hgm : Measurable g := hg.mono.measurable
  obtain ⟨aux_sym_7635, e1⟩ := integrable_integral_eq_lem_10 W (W ⊞₂ x) hg
  obtain ⟨aux_sym_4725, e2⟩ := integrable_integral_eq_lem_10 W x hg
  have hm : AEMeasurable (fun p : ℝ × ℝ => (p.1, p.1 + p.2)) (aux_decl_825 W x) := by fun_prop
  have hf : AEStronglyMeasurable (fun p : ℝ × ℝ => g p.1 * p.2)
      ((aux_decl_825 W x).map fun p => (p.1, p.1 + p.2)) := by fun_prop
  rw [aux_eq_lem_11724] at aux_sym_7635 e1
  rw [integral_map hm hf] at e1
  have h_step_17682 := (integrable_map_measure hf hm).1 aux_sym_7635
  have aux_sym_5959 : Integrable (fun p : ℝ × ℝ => g p.1 * p.1) (aux_decl_825 W x) :=
    (h_step_17682.sub aux_sym_4725).congr (Eventually.of_forall fun p => by
      simp only [Pi.sub_apply, Function.comp_apply]; ring)
  have hW : ∫ p, g p.1 * p.2 ∂aux_decl_825 W W = ∫ p, g p.1 * p.1 ∂aux_decl_825 W x := by
    have := integral_eq_of_measurable_lem W x (G := fun t => g t * t) (hgm.mul measurable_id)
    rw [this, aux_eq_lem_8437, integral_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)]
  rw [e1, e2, (integrable_integral_eq_lem_10 W W hg).2, hW, ← integral_add aux_sym_5959 aux_sym_4725]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  show g p.1 * (p.1 + p.2) = g p.1 * p.1 + g p.1 * p.2
  ring

private theorem aux_eq_lem_12972 (y z : aux_sym_6440 L) : aux_sym_6129 y (y ⊞₂ z) = aux_sym_2804 y ^ 2 + aux_sym_6129 y z := by
  have := dist_lem y (y ⊞₂ z)
  rw [dist_eq_lem_127, aux_eq_lem_15214] at this
  linarith

private theorem aux_eq_lem_5066 (W x : aux_sym_6440 L) {g : ℝ → ℝ} (hg : AuxNs1460 g) :
    comp g hg W ⊞₂ (W ⊞₂ x) = comp g hg W ⊞₂ W ⊞₂ x := by
  have aux_sym_8526 : AuxNs1460 (g + id) := aux_lem_8687 hg AuxNs6457.aux_lem_14963
  have h_step_37944 := aux_eq_lem_10158 g id hg AuxNs6457.aux_lem_14963 aux_sym_8526 W
  rw [aux_eq_lem_174] at h_step_37944
  have aux_sym_1264 : ∀ z, aux_sym_6129 (comp g hg W ⊞₂ W) z = aux_sym_6129 (comp g hg W) z + aux_sym_6129 W z := fun z => by
    rw [h_step_37944, ← aux_eq_lem_2111 W z hg AuxNs6457.aux_lem_14963 aux_sym_8526, aux_eq_lem_174]
  set c := comp g hg W
  have hS : aux_sym_6129 c (W ⊞₂ x) = aux_sym_6129 c W + aux_sym_6129 c x := aux_eq_lem_1929 W x hg
  set s := c ⊞₂ (W ⊞₂ x)
  have e1 : aux_sym_2804 s ^ 2 =
      aux_sym_2804 c ^ 2 + aux_sym_2804 W ^ 2 + aux_sym_2804 x ^ 2 + 2 * aux_sym_6129 W x + 2 * aux_sym_6129 c W + 2 * aux_sym_6129 c x := by
    rw [aux_eq_lem_15214, aux_eq_lem_15214, hS]; ring
  have e2 : aux_sym_2804 (c ⊞₂ W ⊞₂ x) ^ 2 =
      aux_sym_2804 c ^ 2 + aux_sym_2804 W ^ 2 + 2 * aux_sym_6129 c W + aux_sym_2804 x ^ 2 + 2 * (aux_sym_6129 c x + aux_sym_6129 W x) := by
    rw [aux_eq_lem_15214, aux_eq_lem_15214, ← aux_sym_1264]
  refine aux_eq_lem_16131 ?_ ?_
  · nlinarith [aux_sym_6881 s, aux_sym_6881 (c ⊞₂ W ⊞₂ x)]
  · have a1 := aux_sym_1264 s
    have a2 : aux_sym_6129 c s = aux_sym_2804 c ^ 2 + aux_sym_6129 c (W ⊞₂ x) := aux_eq_lem_12972 c _
    have a3 := aux_lem_27896 W c (W ⊞₂ x)
    have aux_sym_6438 := aux_eq_lem_12972 W x
    have aux_sym_6135 := aux_lem_27896 x c (W ⊞₂ x)
    have aux_sym_1912 : aux_sym_6129 x (W ⊞₂ x) = aux_sym_2804 x ^ 2 + aux_sym_6129 x W := by rw [aux_sym_7494]; exact aux_eq_lem_12972 x W
    have := aux_sym_876 s (c ⊞₂ W); have := aux_sym_876 s x; have := aux_sym_876 W c
    have := aux_sym_876 x c; have := aux_sym_876 x W
    rw [e2]
    linarith

private theorem of_nnreal_lem_180 {φ ψ : ℝ → ℝ} (hφ : AuxNs1460 φ) (hψ : AuxNs1460 ψ) (V x : aux_sym_6440 L) (e : ℝ≥0)
    (he : e ∈ Set.Ioi 0) : comp φ hφ V ⊞₂ (comp ψ hψ V ⊞₂ e • V ⊞₂ x) =
      comp φ hφ V ⊞₂ (comp ψ hψ V ⊞₂ e • V) ⊞₂ x := by
  have aux_sym_7719 : (0 : ℝ) < e := NNReal.coe_pos.2 he
  have hl := aux_lem_25241 aux_sym_7719.le
  have hF : AuxNs1460 (ψ + fun t => (e : ℝ) * t) := aux_lem_8687 hψ hl
  have hbe : comp ψ hψ V ⊞₂ e • V = comp _ hF V := by
    rw [eq_of_nnreal_lem_81 e hl V]; exact aux_eq_lem_10158 ψ _ hψ hl hF V
  obtain ⟨k, hk, hk'⟩ := aux_eq_lem_14388 hψ aux_sym_7719
  have h_step_8811 := aux_lem_25879 hφ hk
  have h_step_55675 : (φ ∘ k) ∘ (ψ + fun t => (e : ℝ) * t) = φ :=
    funext fun t => by simp only [Function.comp_apply, Pi.add_apply, hk']
  have ha : comp φ hφ V = comp (φ ∘ k) h_step_8811 (comp _ hF V) := by
    rw [aux_lem_23827 hF h_step_8811 (aux_lem_25879 h_step_8811 hF)]; exact aux_eq_lem_8376 h_step_55675.symm V
  rw [hbe, ha]
  exact aux_eq_lem_5066 _ x h_step_8811

theorem aux_eq_lem_9626 (φ ψ : ℝ → ℝ) (hφ : AuxNs1460 φ) (hψ : AuxNs1460 ψ) (h : AuxNs1460 (φ + ψ)) (V x : aux_sym_6440 L) :
    comp φ hφ V ⊞₂ (comp ψ hψ V ⊞₂ x) = comp (φ + ψ) h V ⊞₂ x := by
  rw [← aux_eq_lem_10158 φ ψ hφ hψ h V]
  have key := of_nnreal_lem_180 hφ hψ V x
  have aux_sym_3044 : ∀ {f g : ℝ≥0 → aux_sym_6440 L}, Continuous f → Continuous g → Continuous fun e => f e ⊞₂ g e :=
    fun hf hg => continuous_lem_69.comp₂ hf hg
  have cs : Continuous fun e : ℝ≥0 => e • V :=
    aux_sym_10020.continuous_lem_7.comp₂ continuous_id continuous_const
  have h_step_48022 := aux_sym_3044 (f := fun _ => comp ψ hψ V) continuous_const cs
  have := tendsto_nhds_unique (l := 𝓝[>] (0 : ℝ≥0))
    (((aux_sym_3044 continuous_const (aux_sym_3044 h_step_48022 continuous_const)).tendsto 0).mono_left nhdsWithin_le_nhds)
    ((((aux_sym_3044 (aux_sym_3044 continuous_const h_step_48022) continuous_const).tendsto 0).mono_left
      nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall fun e he => (key e he).symm))
  rwa [aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_4274] at this

end aux_sym_6440

end aux_sym_4249
