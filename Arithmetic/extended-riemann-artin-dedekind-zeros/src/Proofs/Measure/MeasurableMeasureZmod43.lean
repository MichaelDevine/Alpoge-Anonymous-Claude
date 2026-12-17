module

public import Proofs.Measure.MeasureZmodPrime88
public import Proofs.Measure.MeasureFilterDist28
import Proofs.Measure.MeasurableMeasureIntegralEqZero5
import Proofs.Measure.MeasurableMeasureIntegral104
import Proofs.General.Nnreal45
import Proofs.Measure.MeasureFilterDistEqZero3
import Proofs.Finset.SubgroupFinsetIff
import Proofs.Measure.MeasureFilterDistExists3
import Proofs.Topology.FilterContinuousDistMem2
import Proofs.Measure.MeasurableMeasureZmod44
import Proofs.Measure.MeasureZmodPrime86

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem aux_lem_26484 {Γ Δ : Type} {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} {y : W.M.F} (hy : aux_sym_34 Z y)
    (h : auxDef_10189 Z Z') : aux_sym_34 Z' y :=
  fun g hg => hy g (AuxNs811.aux_eq_lem_15845 h hg)

private theorem aux_lem_13472 {Γ : Type} {Z : aux_sym_1797 → Γ} {x y : W.M.F} (hx : aux_sym_34 Z x) (hy : aux_sym_34 Z y) :
    aux_sym_34 Z (x ⊞₂ y) :=
  fun g hg => by rw [aux_sym_5795, hx g hg, hy g hg]

private theorem of_nnreal_lem_444 {Γ : Type} {Z : aux_sym_1797 → Γ} {x : W.M.F} (hx : aux_sym_34 Z x) (t : ℝ≥0) : aux_sym_34 Z (t • x) :=
  fun g hg => by rw [smul_comm g t x, hx g hg]

private theorem aux_lem_16722 {Γ₁ Γ₂ h_step_42516 : Type} {Z₁ : aux_sym_1797 → Γ₁} {Z₂ : aux_sym_1797 → Γ₂} (f : Γ₁ → Γ₂ → h_step_42516) :
    auxDef_10189 (fun ω => f (Z₁ ω) (Z₂ ω)) (aux_sym_352 Z₁ Z₂) := by
  intro ω ω' h
  simp only [aux_sym_352, Prod.mk.injEq] at h
  simp only [h.1, h.2]

private theorem aux_lem_15558 {Γ₀ Γ₁ : Type} [Fintype Γ₀] [Fintype Γ₁] [AddCommGroup Γ₀] [AddCommGroup Γ₁]
    {X : aux_sym_1797 → Γ₀} (hX : AuxNs2909 X) (f : Γ₀ →+ Γ₁) (hf : Function.Surjective f) {Y : aux_sym_1797 → Γ₁}
    (hY : ∀ ω, Y ω = f (X ω)) : AuxNs2909 Y := by
  have h_step_10042 : Y = f ∘ X := funext hY
  rw [h_step_10042]
  exact hX.comp (aux_lem_30302 f hf)

private theorem of_nnreal_lem_471 {a b : ℕ → ℝ → ℝ≥0} (ha : aux_sym_9833.AuxNs5949 n a) (hb : aux_sym_9833.AuxNs5949 n b) :
    aux_sym_9833.AuxNs5949 n fun i μ => max (a i μ) (b i μ) := by
  obtain ⟨m₁, ⟨B₁, hB₁⟩, d₁, z₁⟩ := ha
  obtain ⟨m₂, ⟨B₂, hB₂⟩, d₂, z₂⟩ := hb
  refine ⟨fun m => (m₁ m).max (m₂ m), ⟨max B₁ B₂, fun m μ => max_le_max (hB₁ m μ) (hB₂ m μ)⟩,
    fun m μ => max_le_max (d₁ m μ) (d₂ m μ), fun m hm => ?_⟩
  funext μ
  simp [z₁ m hm, z₂ m hm]

private theorem of_nnreal_lem_472 {a b : ℕ → ℝ → ℝ≥0} (ha : aux_sym_9833.AuxNs5949 n a) (hb : aux_sym_9833.AuxNs5949 n b) :
    aux_sym_9833.AuxNs5949 n fun i μ => min (a i μ) (b i μ) := by
  obtain ⟨m₁, ⟨B₁, hB₁⟩, d₁, z₁⟩ := ha
  obtain ⟨m₂, -, d₂, z₂⟩ := hb
  refine ⟨fun m => (m₁ m).min (m₂ m), ⟨B₁, fun m μ => (min_le_left _ _).trans (hB₁ m μ)⟩,
    fun m μ => min_le_min (d₁ m μ) (d₂ m μ), fun m hm => ?_⟩
  funext μ
  simp [z₁ m hm, z₂ m hm]

theorem of_measurable_zmod_lem_8 (hW : aux_sym_9833.auxDef_5356) {ξ₁ ξ₂ : σ → ℕ → ℝ → ℝ≥0} (h₁ : ∀ α, aux_sym_9833.AuxNs5949 n (ξ₁ α))
    (h₂ : ∀ α, aux_sym_9833.AuxNs5949 n (ξ₂ α)) {K : ℝ≥0} (hK₁ : ∀ α i, ∀ μ ∈ aux_decl_165 p, ξ₁ α i μ ≤ K)
    (hK₂ : ∀ α i, ∀ μ ∈ aux_decl_165 p, ξ₂ α i μ ≤ K) {c : σ → ℝ → ℝ≥0} (hc : ∀ α, Measurable (c α))
    (aux_sym_10764 : ∀ α i, ∀ μ ∈ aux_decl_165 p, ξ₂ α i μ - c α μ ≤ ξ₁ α i μ - c α μ)
    (h_step_7145 : ∀ α i, ∀ μ ∈ aux_decl_165 p, min (ξ₁ α i μ) (c α μ) ≤ min (ξ₂ α i μ) (c α μ))
    {h : (aux_sym_1797 → σ → ZMod (p ^ n)) → W.M.F} (hh : Eqv h) {δ₁ δ₂ : ℝ}
    (hl₁ : distDef_23 δ₁ (aux_sym_9833.Cone.aux_decl_413 S n ξ₁) h) (hl₂ : distDef_23 δ₂ (aux_sym_9833.Cone.aux_decl_413 S n ξ₂) h) :
    distDef_23 (δ₁ + δ₂) (aux_sym_9833.Cone.aux_decl_413 S n fun α i μ => max (ξ₁ α i μ) (ξ₂ α i μ)) h := by
  classical
  intro E T h_step_25955
  have hmax : ∀ α, aux_sym_9833.AuxNs5949 n fun i μ => max (ξ₁ α i μ) (ξ₂ α i μ) :=
    fun α => of_nnreal_lem_471 (h₁ α) (h₂ α)
  have aux_sym_2099 : ∀ α, aux_sym_9833.AuxNs5949 n fun i μ => min (ξ₁ α i μ) (ξ₂ α i μ) :=
    fun α => of_nnreal_lem_472 (h₁ α) (h₂ α)
  obtain ⟨Δ, hΔ, h_step_43902⟩ := aux_lem_9289 (σ → ZMod (p ^ n)) h_step_25955.1
  have hX : AuxNs2909 (aux_sym_352 Δ (aux_sym_352 E T)) := aux_sym_3104.2 ⟨hΔ, h_step_25955, h_step_43902⟩
  let aux_sym_4684 := AddMonoidHom.fst (σ → ZMod (p ^ n)) ((σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)))
  let aux_sym_1895 := (AddMonoidHom.fst (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n))).comp
    (AddMonoidHom.snd (σ → ZMod (p ^ n)) ((σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n))))
  let tt := (AddMonoidHom.snd (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n))).comp
    (AddMonoidHom.snd (σ → ZMod (p ^ n)) ((σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n))))
  have u1 : AuxNs2909 (aux_sym_352 E Δ) := aux_lem_15558 hX (aux_sym_1895.prod aux_sym_4684)
    (by rintro ⟨u, v⟩; exact ⟨(v, (u, 0)), by simp [aux_sym_1895, aux_sym_4684]⟩) (fun ω => by simp [aux_sym_1895, aux_sym_4684])
  have aux_sym_8753 : AuxNs2909 (aux_sym_352 (fun ω => E ω + T ω) Δ) := aux_lem_15558 hX ((aux_sym_1895 + tt).prod aux_sym_4684)
    (by rintro ⟨u, v⟩; exact ⟨(v, (u, 0)), by simp [aux_sym_1895, aux_sym_4684, tt]⟩) (fun ω => by simp [aux_sym_1895, aux_sym_4684, tt])
  have aux_sym_10939 : AuxNs2909 (aux_sym_352 (fun ω => E ω - Δ ω) T) := aux_lem_15558 hX ((aux_sym_1895 - aux_sym_4684).prod tt)
    (by rintro ⟨u, v⟩; exact ⟨(0, (u, v)), by simp [aux_sym_1895, aux_sym_4684, tt]⟩) (fun ω => by simp [aux_sym_1895, aux_sym_4684, tt])
  have u4 : AuxNs2909 (aux_sym_352 (fun ω => E ω + T ω - Δ ω) (aux_sym_352 E T)) := aux_lem_15558 hX ((aux_sym_1895 + tt - aux_sym_4684).prod (aux_sym_1895.prod tt))
    (by rintro ⟨w, u, v⟩; exact ⟨(u + v - w, (u, v)), by simp [aux_sym_1895, aux_sym_4684, tt]⟩) (fun ω => by simp [aux_sym_1895, aux_sym_4684, tt])
  have h_step_45198 : AuxNs2909 (aux_sym_352 E (aux_sym_352 (fun ω => E ω - Δ ω) T)) := aux_lem_15558 hX (aux_sym_1895.prod ((aux_sym_1895 - aux_sym_4684).prod tt))
    (by rintro ⟨u, w, v⟩; exact ⟨(u - w, (u, v)), by simp [aux_sym_1895, aux_sym_4684, tt]⟩) (fun ω => by simp [aux_sym_1895, aux_sym_4684, tt])
  have h_step_16111 : AuxNs2909 (aux_sym_352 (aux_sym_352 E Δ) T) := aux_lem_15558 hX ((aux_sym_1895.prod aux_sym_4684).prod tt)
    (by rintro ⟨⟨u, v⟩, w⟩; exact ⟨(v, (u, w)), by simp [aux_sym_1895, aux_sym_4684, tt]⟩) (fun ω => by simp [aux_sym_1895, aux_sym_4684, tt])
  have h_step_49931 : AuxNs2909 (aux_sym_352 (aux_sym_352 (fun ω => E ω + T ω) Δ) T) := aux_lem_15558 hX (((aux_sym_1895 + tt).prod aux_sym_4684).prod tt)
    (by rintro ⟨⟨u, v⟩, w⟩; exact ⟨(v, (u - w, w)), by simp [aux_sym_1895, aux_sym_4684, tt]⟩) (fun ω => by simp [aux_sym_1895, aux_sym_4684, tt])
  have h_step_19994 : AuxNs2909 (aux_sym_352 E (fun ω => E ω - Δ ω)) := aux_lem_15558 hX (aux_sym_1895.prod (aux_sym_1895 - aux_sym_4684))
    (by rintro ⟨u, w⟩; exact ⟨(u - w, (u, 0)), by simp [aux_sym_1895, aux_sym_4684]⟩) (fun ω => by simp [aux_sym_1895, aux_sym_4684])
  have h_step_54870 : AuxNs2909 (aux_sym_352 (fun ω => E ω + T ω) (fun ω => E ω + T ω - Δ ω)) := aux_lem_15558 hX ((aux_sym_1895 + tt).prod (aux_sym_1895 + tt - aux_sym_4684))
    (by rintro ⟨u, w⟩; exact ⟨(u - w, (u, 0)), by simp [aux_sym_1895, aux_sym_4684, tt]⟩) (fun ω => by simp [aux_sym_1895, aux_sym_4684, tt])
  have aux_sym_1326 : AuxNs2909 E := (aux_sym_3104.1 h_step_25955).1
  have aux_sym_2267 : AuxNs2909 T := (aux_sym_3104.1 h_step_25955).2.1
  have aux_sym_5034 : AuxNs2909 fun ω => E ω + T ω := (aux_sym_3104.1 aux_sym_8753).1
  have h_step_20920 : AuxNs2909 fun ω => E ω + T ω - Δ ω := (aux_sym_3104.1 u4).1
  have h_step_8013 : AuxNs2909 fun ω => E ω - Δ ω := (aux_sym_3104.1 aux_sym_10939).1
  have aux_sym_7366 : ∀ {a : σ → ℕ → ℝ → ℝ≥0}, (∀ α, aux_sym_9833.AuxNs5949 n (a α)) → ∀ {F : aux_sym_1797 → σ → ZMod (p ^ n)}, AuxNs2909 F →
      aux_sym_34 F (aux_sym_9833.Cone.aux_decl_413 S n a F) := fun ha _ hF => aux_sym_9833.Cone.aux_lem_11205 S ha hF
  have aux_sym_5410 : ∀ {a : σ → ℕ → ℝ → ℝ≥0}, (∀ α, aux_sym_9833.AuxNs5949 n (a α)) → ∀ {F : aux_sym_1797 → σ → ZMod (p ^ n)}, AuxNs2909 F →
      AuxNs3846 (aux_sym_9833.Cone.aux_decl_413 S n a F) := fun ha F hF => (aux_sym_9833.Cone.aux_lem_11819 S ha).aux_sym_3123 F hF
  have h_step_46399 : aux_sym_34 T (h T) := fun g hg => by rw [hh g T aux_sym_2267, hg]
  have h_step_53760 : aux_sym_34 T (0 : W.M.F) := fun g _ => aux_sym_9332 g
  have h_step_48634 : aux_sym_34 Δ (K • aux_sym_9505 W Δ) := of_nnreal_lem_444 (aux_sym_9660 hΔ.1) K
  have h_step_55084 : AuxNs3846 (K • aux_sym_9505 W Δ) := (aux_lem_13361 hΔ.1).smul K
  have aux_sym_1011 : aux_sym_34 Δ (aux_sym_9833.Cone.aux_decl_413 S n (fun α i μ => min (ξ₁ α i μ) (ξ₂ α i μ)) Δ ⊞₂ K • aux_sym_9505 W Δ) :=
    aux_lem_13472 (aux_sym_7366 aux_sym_2099 hΔ) h_step_48634
  have h_step_32105 := MeasureZmodNs93.of_zmod_nnreal_lem_93 S hW aux_sym_2099 K hΔ
  have aux_sym_9789 := MeasurableMeasureNs39.of_measurable_zmod_lem_4 S hW h₁ h₂ hK₁ hK₂ hc aux_sym_10764 h_step_7145 u1
  have h_step_24890 := MeasurableMeasureNs39.of_measurable_zmod_lem_4 S hW h₁ h₂ hK₁ hK₂ hc aux_sym_10764 h_step_7145 aux_sym_8753
  beta_reduce at h_step_24890
  set aux_sym_2803 := K • aux_sym_9505 W Δ with h_step_19436
  set z := aux_sym_9833.Cone.aux_decl_413 S n (fun α i μ => min (ξ₁ α i μ) (ξ₂ α i μ)) Δ ⊞₂ aux_sym_2803 with hz
  set P₁ := aux_sym_9833.Cone.aux_decl_413 S n ξ₁ with hP₁
  set P₂ := aux_sym_9833.Cone.aux_decl_413 S n ξ₂ with hP₂
  set Pm := aux_sym_9833.Cone.aux_decl_413 S n fun α i μ => max (ξ₁ α i μ) (ξ₂ α i μ) with h_step_1237
  set U : aux_sym_1797 → σ → ZMod (p ^ n) := fun ω => E ω + T ω with hU
  set V : aux_sym_1797 → σ → ZMod (p ^ n) := fun ω => E ω + T ω - Δ ω with hV
  set E' : aux_sym_1797 → σ → ZMod (p ^ n) := fun ω => E ω - Δ ω with h_step_42058
  have h_step_40986 : aux_sym_34 (aux_sym_352 E T) (Pm U) := aux_lem_26484 (aux_sym_7366 hmax aux_sym_5034) (aux_lem_16722 fun a b => a + b)
  have h_step_16965 : aux_sym_34 (aux_sym_352 E T) (Pm E) := aux_lem_26484 (aux_sym_7366 hmax aux_sym_1326) (aux_sym_1069.aux_sym_10186 E T)
  have h_step_32247 : aux_sym_34 (aux_sym_352 E T) (h T) := aux_lem_26484 h_step_46399 (aux_sym_1069.aux_sym_2975 E T)
  have h_step_23488 := dist_eq_lem_62 h_step_43902 h_step_32105 aux_sym_1011 (aux_lem_13472 h_step_40986 h_step_32247) (aux_lem_13472 h_step_16965 h_step_32247)
  have h_step_42113 := dist_eq_lem_62 h_step_43902 h_step_32105 aux_sym_1011 h_step_40986 h_step_32247
  have aux_sym_10333 := dist_eq_lem_62 h_step_43902 h_step_32105 aux_sym_1011 h_step_16965 h_step_32247
  have aux_sym_7635 : Indep E Δ := (aux_sym_3104.1 u1).2.2
  have aux_sym_4725 : Indep U Δ := (aux_sym_3104.1 aux_sym_8753).2.2
  have aux_sym_9517 : Indep (aux_sym_352 E Δ) T := (aux_sym_3104.1 h_step_16111).2.2
  have aux_sym_8646 : Indep (aux_sym_352 U Δ) T := (aux_sym_3104.1 h_step_49931).2.2
  have aux_sym_8364 : Indep E E' := (aux_sym_3104.1 h_step_19994).2.2
  have aux_sym_3762 : Indep U V := (aux_sym_3104.1 h_step_54870).2.2
  have aux_sym_3082 : auxDef_10189 V (aux_sym_352 U Δ) := aux_lem_16722 fun u d => u - d
  have h_step_24748 : auxDef_10189 E' (aux_sym_352 E Δ) := aux_lem_16722 fun u d => u - d
  have h_step_26159 : aux_sym_34 (aux_sym_352 U Δ) (P₁ U ⊞₂ P₂ V) :=
    aux_lem_13472 (aux_lem_26484 (aux_sym_7366 h₁ aux_sym_5034) (aux_sym_1069.aux_sym_10186 U Δ)) (aux_lem_26484 (aux_sym_7366 h₂ h_step_20920) aux_sym_3082)
  have aux_sym_8277 : aux_sym_34 (aux_sym_352 E Δ) (P₁ E ⊞₂ P₂ E') :=
    aux_lem_13472 (aux_lem_26484 (aux_sym_7366 h₁ aux_sym_1326) (aux_sym_1069.aux_sym_10186 E Δ)) (aux_lem_26484 (aux_sym_7366 h₂ h_step_8013) h_step_24748)
  have h_step_51450 : AuxNs3846 (P₁ U ⊞₂ P₂ V) := (aux_eq_lem_716 aux_sym_3762 (aux_sym_5410 h₁ aux_sym_5034) (aux_sym_7366 h₁ aux_sym_5034) (aux_sym_7366 h₂ h_step_20920)).2 (aux_sym_5410 h₂ h_step_20920)
  have h_step_51281 : AuxNs3846 (P₁ E ⊞₂ P₂ E') := (aux_eq_lem_716 aux_sym_8364 (aux_sym_5410 h₁ aux_sym_1326) (aux_sym_7366 h₁ aux_sym_1326) (aux_sym_7366 h₂ h_step_8013)).2 (aux_sym_5410 h₂ h_step_8013)
  have h_step_35959 : AuxNs3846 ((P₁ U ⊞₂ P₂ V) ⊞₂ aux_sym_2803) := by
    rw [h_step_24890]; exact (aux_eq_lem_716 aux_sym_4725 (aux_sym_5410 hmax aux_sym_5034) (aux_sym_7366 hmax aux_sym_5034) aux_sym_1011).2 h_step_32105
  have h_step_19726 : AuxNs3846 ((P₁ E ⊞₂ P₂ E') ⊞₂ aux_sym_2803) := by
    rw [aux_sym_9789]; exact (aux_eq_lem_716 aux_sym_7635 (aux_sym_5410 hmax aux_sym_1326) (aux_sym_7366 hmax aux_sym_1326) aux_sym_1011).2 h_step_32105
  have h_step_31168 := (dist_eq_lem_155 aux_sym_8646 h_step_51450 h_step_55084 h_step_35959 h_step_26159 (aux_lem_26484 h_step_48634 (aux_sym_1069.aux_sym_2975 U Δ)) h_step_46399 h_step_53760).2.2
  have h_step_16931 := (dist_eq_lem_155 aux_sym_9517 h_step_51281 h_step_55084 h_step_19726 aux_sym_8277 (aux_lem_26484 h_step_48634 (aux_sym_1069.aux_sym_2975 E Δ)) h_step_46399 h_step_53760).2.2
  simp only [aux_sym_4274] at h_step_31168 h_step_16931
  have aux_sym_6145 : Indep V (aux_sym_352 E T) := (aux_sym_3104.1 u4).2.2
  have h_step_41917 : aux_sym_34 (aux_sym_352 E T) (P₁ U) := aux_lem_26484 (aux_sym_7366 h₁ aux_sym_5034) (aux_lem_16722 fun a b => a + b)
  have h_step_10773 : aux_sym_34 (aux_sym_352 E T) (P₁ E) := aux_lem_26484 (aux_sym_7366 h₁ aux_sym_1326) (aux_sym_1069.aux_sym_10186 E T)
  have h_step_36090 := dist_eq_lem_62 aux_sym_6145 (aux_sym_5410 h₂ h_step_20920) (aux_sym_7366 h₂ h_step_20920) h_step_41917 h_step_32247
  have h_step_53891 := dist_eq_lem_62 aux_sym_6145 (aux_sym_5410 h₂ h_step_20920) (aux_sym_7366 h₂ h_step_20920) h_step_10773 h_step_32247
  have aux_sym_6133 := dist_eq_lem_62 aux_sym_6145 (aux_sym_5410 h₂ h_step_20920) (aux_sym_7366 h₂ h_step_20920) (aux_lem_13472 h_step_41917 h_step_32247) (aux_lem_13472 h_step_10773 h_step_32247)
  have h_step_25720 : dist ((P₁ U ⊞₂ P₂ V) ⊞₂ h T) ((P₁ E ⊞₂ P₂ V) ⊞₂ h T) ≤ δ₁ := by
    rw [aux_sym_7494 (P₁ U), aux_sym_7494 (P₁ E), ← h_step_36090.2, ← h_step_53891.2, aux_sym_6133.1]
    exact hl₁ E T h_step_25955
  have aux_sym_8537 : Indep E (aux_sym_352 E' T) := (aux_sym_3104.1 h_step_45198).2.2
  have h_step_13526 : auxDef_10189 V (aux_sym_352 E' T) := by
    intro ω ω' hw
    simp only [aux_sym_352, Prod.mk.injEq, h_step_42058] at hw
    simp only [hV]
    calc E ω + T ω - Δ ω = (E ω - Δ ω) + T ω := by abel
      _ = (E ω' - Δ ω') + T ω' := by rw [hw.1, hw.2]
      _ = E ω' + T ω' - Δ ω' := by abel
  have h_step_6514 : aux_sym_34 (aux_sym_352 E' T) (P₂ V) := aux_lem_26484 (aux_sym_7366 h₂ h_step_20920) h_step_13526
  have h_step_19884 : aux_sym_34 (aux_sym_352 E' T) (P₂ E') := aux_lem_26484 (aux_sym_7366 h₂ h_step_8013) (aux_sym_1069.aux_sym_10186 E' T)
  have h_step_45094 : aux_sym_34 (aux_sym_352 E' T) (h T) := aux_lem_26484 h_step_46399 (aux_sym_1069.aux_sym_2975 E' T)
  have h_step_16395 := dist_eq_lem_62 aux_sym_8537 (aux_sym_5410 h₁ aux_sym_1326) (aux_sym_7366 h₁ aux_sym_1326) h_step_6514 h_step_45094
  have h_step_29605 := dist_eq_lem_62 aux_sym_8537 (aux_sym_5410 h₁ aux_sym_1326) (aux_sym_7366 h₁ aux_sym_1326) h_step_19884 h_step_45094
  have aux_sym_6595 := dist_eq_lem_62 aux_sym_8537 (aux_sym_5410 h₁ aux_sym_1326) (aux_sym_7366 h₁ aux_sym_1326) (aux_lem_13472 h_step_6514 h_step_45094) (aux_lem_13472 h_step_19884 h_step_45094)
  have h_step_48173 : dist ((P₁ E ⊞₂ P₂ V) ⊞₂ h T) ((P₁ E ⊞₂ P₂ E') ⊞₂ h T) ≤ δ₂ := by
    rw [← h_step_16395.2, ← h_step_29605.2, aux_sym_6595.1]
    have h5 := hl₂ E' T aux_sym_10939
    have h_step_33882 : (fun ω => E' ω + T ω) = V := by
      funext ω; simp only [hV, h_step_42058]; abel
    rw [h_step_33882] at h5
    exact h5
  calc dist (Pm U ⊞₂ h T) (Pm E ⊞₂ h T)
      = dist (z ⊞₂ (Pm U ⊞₂ h T)) (z ⊞₂ (Pm E ⊞₂ h T)) := h_step_23488.1.symm
    _ = dist (((P₁ U ⊞₂ P₂ V) ⊞₂ h T) ⊞₂ aux_sym_2803) (((P₁ E ⊞₂ P₂ E') ⊞₂ h T) ⊞₂ aux_sym_2803) := by
        rw [h_step_42113.2, aux_sym_10333.2, aux_sym_7494 z (Pm U), aux_sym_7494 z (Pm E), ← h_step_24890, ← aux_sym_9789, h_step_31168, h_step_16931]
    _ ≤ dist ((P₁ U ⊞₂ P₂ V) ⊞₂ h T) ((P₁ E ⊞₂ P₂ E') ⊞₂ h T) + dist aux_sym_2803 aux_sym_2803 :=
        aux_sym_10020.AuxNs3948.dist_lem_19 _ _ _ _
    _ = dist ((P₁ U ⊞₂ P₂ V) ⊞₂ h T) ((P₁ E ⊞₂ P₂ E') ⊞₂ h T) := by rw [dist_self, add_zero]
    _ ≤ dist ((P₁ U ⊞₂ P₂ V) ⊞₂ h T) ((P₁ E ⊞₂ P₂ V) ⊞₂ h T) +
          dist ((P₁ E ⊞₂ P₂ V) ⊞₂ h T) ((P₁ E ⊞₂ P₂ E') ⊞₂ h T) := dist_triangle _ _ _
    _ ≤ δ₁ + δ₂ := add_le_add h_step_25720 h_step_48173

end aux_sym_10207.aux_sym_305
