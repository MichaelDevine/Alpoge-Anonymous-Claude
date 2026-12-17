module
public import Proofs.Measure.MeasurableMeasureIntegral124
public import Proofs.Measure.MeasurableMeasureZmod71

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : aux_sym_1797 → ZMod (p ^ n)}

theorem aux_sym_3613 (ha : AuxNs5949 n a) (hb : AuxNs5949 n b) (h : ∀ i, ∀ μ ∈ aux_decl_165 p, a i μ ≤ b i μ) :
    Le (zmodPrimeNnrealDef_6 S n a) (zmodPrimeNnrealDef_6 S n b) := by
  have hs := Order.zmod_lem_67 S ha hb 0 (fun m μ hμ => by simpa using h m μ hμ) 1
  simp only [Fin.val_zero, pow_zero, mul_one] at hs
  exact AuxNs4970.aux_iff_lem_1824.1 hs

theorem of_nnreal_lem_111 (ha : AuxNs5949 n a) {ϱ : ℝ≥0} (h : ∀ μ ∈ aux_decl_165 p, a 0 μ ≤ ϱ) :
    Le (zmodPrimeNnrealDef_6 S n a) fun E => ϱ • aux_sym_9505 W E := by
  have h_step_26231 := Order.aux_lem_15404 ha
  have aux_sym_7917 : ∃ B : ℝ≥0, ∀ μ, a 0 μ ≤ B := by obtain ⟨B, hB⟩ := ha.2.1; exact ⟨B, hB 0⟩
  have h_step_26491 : aux_sym_8188 p (aux_sym_9833.aux_sym_23 p (a 0)) := Order.of_measurable_nnreal_lem_3 (ha.1 0) aux_sym_7917
  have h1 : Le (zmodPrimeNnrealDef_6 S n a) (zmodPrimeNnrealDef_6 S n (auxDef_5939 n (a 0))) := by
    refine aux_sym_3613 S ha h_step_26231 fun i μ _ => ?_
    unfold auxDef_5939
    split_ifs with hi
    · exact Order.aux_lem_30506 ha μ (Nat.zero_le i)
    · simp [ha.2.2.2 i (not_lt.1 hi)]
  have h2 : Le (zmodPrimeNnrealDef_6 S n (auxDef_5939 n (a 0))) fun E => ϱ • aux_sym_9505 W E := by
    intro E E' hE
    have hsum : AuxNs2909 (fun ω => E ω + E' ω) := (AuxNs2909.aux_lem_5600 hE id).aux_decl_90
    rw [eq_of_measurable_nnreal_lem_4 S (ha.1 0) aux_sym_7917 le_rfl hsum, eq_of_measurable_nnreal_lem_4 S (ha.1 0) aux_sym_7917 le_rfl hE.aux_decl_90]
    refine S.aux_sym_9613 h_step_26491 (fun μ => ?_) le_rfl E E' hE
    rw [Order.aux_eq_lem_14884]
    split_ifs with hμ
    · exact h μ hμ
    · exact zero_le
  exact Le.trans (aux_sym_460 S ha).eqv (aux_sym_460 S h_step_26231) ((aux_lem_8376 (W := W)).eqv.smul ϱ) h1 h2

theorem zmod_lem_72 (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) (i : Fin 2) (h : ∀ m, ∀ μ ∈ aux_decl_165 p, a (m + i) μ ≤ c m μ)
    (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n)) {E E' : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E E')) :
    zmodPrimeNnrealDef_6 S n a (fun ω => β * E ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E' ω) ⊞₂ zmodPrimeNnrealDef_6 S n c E' =
      zmodPrimeNnrealDef_6 S n a E ⊞₂ zmodPrimeNnrealDef_6 S n c E' := by
  have hβ : (fun ω => β * E ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E' ω) =
      fun ω => (β : ZMod (p ^ n)) * (E ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * ((↑β⁻¹ : ZMod (p ^ n)) * χ) * E' ω) := by
    funext ω
    have hu : (β : ZMod (p ^ n)) * (↑β⁻¹ : ZMod (p ^ n)) = 1 := Units.mul_inv β
    linear_combination (-(p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E' ω) * hu
  rw [hβ, eq_of_zmod_lem_334 S ha β (AuxNs4970.of_zmod_lem_22 hE _).aux_decl_90]
  exact Order.zmod_lem_67 S ha hc i h _ E E' hE

theorem eq_of_zmod_nnreal_lem_49 {Δ : Type} {Z : aux_sym_1797 → Δ} (κ : Δ → ZMod (p ^ n)) (ha : AuxNs5949 n a) {ϱ : ℝ≥0}
    (h : ∀ μ ∈ aux_decl_165 p, a 0 μ ≤ ϱ) (hE : AuxNs2909 E) (hi : Indep E Z) :
    zmodPrimeNnrealDef_6 S n a (fun ω => E ω + κ (Z ω)) ⊞₂ ϱ • aux_sym_9505 W Z = zmodPrimeNnrealDef_6 S n a E ⊞₂ ϱ • aux_sym_9505 W Z :=
  eq_of_nnreal_lem_301 (aux_sym_460 S ha).eqv (of_nnreal_lem_111 S ha h) hE hi κ

theorem dist_le_of_zmod_nnreal_lem_13 (ha : AuxNs5949 n a) {ϱ : ℝ≥0} (h : ∀ μ ∈ aux_decl_165 p, a 0 μ ≤ ϱ) {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}
    (h₁ : AuxNs2909 E₁) (h₂ : AuxNs2909 E₂) :
    dist (zmodPrimeNnrealDef_6 S n a E₁) (zmodPrimeNnrealDef_6 S n a E₂) ≤ 4 * ϱ * √(H fun ω => E₁ ω - E₂ ω) := by
  have hm := AuxNs462 (aux_sym_460 S ha).eqv (aux_sym_85.1 (of_nnreal_lem_111 S ha h)) h₁ h₂
  simpa using hm

theorem eq_of_zmod_lem_341 (ha : AuxNs5949 n a) (hb : AuxNs5949 n b) (hc : AuxNs5949 n c) (he : AuxNs5949 n e)
    (hca : ∀ i, ∀ μ ∈ aux_decl_165 p, c i μ ≤ a i μ) (h_step_42796 : ∀ i, ∀ μ ∈ aux_decl_165 p, e i μ ≤ b i μ)
    {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (v : OnePoint (ZMod p)) :
    aux_sym_6129 (zmodNnrealDef_14 S n a c E₁ E₂ v) (zmodNnrealDef_14 S n b e E₁ E₂ v) = aux_decl_156 p n a b + aux_decl_156 p n c e := by
  obtain ⟨hL, -, -⟩ := aux_lem_14401 (p := p) hE v
  have fix : ∀ {d : ℕ → ℝ → ℝ≥0} {X : aux_sym_1797 → ZMod (p ^ n)}, AuxNs5949 n d → AuxNs2909 X →
      AuxNs3846 (zmodPrimeNnrealDef_6 S n d X) ∧ aux_sym_34 X (zmodPrimeNnrealDef_6 S n d X) := fun hd hX => (S.aux_lem_5543 hX).2 _ (aux_sym_6999 S hd)
  have hab : AuxNs3846 (zmodPrimeNnrealDef_6 S n a (aux_sym_4010 E₁ E₂ v) ⊞₂ zmodPrimeNnrealDef_6 S n b (aux_sym_4010 E₁ E₂ v)) :=
    ((S.aux_lem_5543 hL.aux_decl_90).2 _ (Cone.box (aux_sym_6999 S ha) (aux_sym_6999 S hb))).1
  unfold zmodNnrealDef_14 aux_sym_5829
  rw [(dist_eq_lem_155 hL.aux_lem_150 (fix ha hL.aux_decl_90).1 (fix hb hL.aux_decl_90).1 hab (fix ha hL.aux_decl_90).2 (fix hb hL.aux_decl_90).2
    (fix hc hL.snd).2 (fix he hL.snd).2).2.1, aux_eq_lem_13245 S ha hb hL.aux_decl_90, aux_eq_lem_13245 S hc he hL.snd]

private theorem eq_of_zmod_lem_211 (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) (hca : ∀ i, ∀ μ ∈ aux_decl_165 p, c i μ ≤ a i μ)
    {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) {v w : OnePoint (ZMod p)} (hvw : v ≠ w) :
    zmodNnrealDef_14 S n a c E₁ E₂ v = zmodPrimeNnrealDef_6 S n a (aux_sym_4010 E₁ E₂ v) ⊞₂ zmodPrimeNnrealDef_6 S n c (aux_sym_4010 E₁ E₂ w) ∧
      AuxNs2909 (aux_sym_352 (aux_sym_4010 E₁ E₂ v) (aux_sym_4010 E₁ E₂ w)) := by
  obtain ⟨hL, -, -⟩ := aux_lem_14401 (p := p) hE v
  obtain ⟨β, χ, hw⟩ := Order.zmod_eq_lem_89 (E₁ := E₁) (E₂ := E₂) hvw
  have hs := zmod_lem_72 S hc ha 0 (fun m μ hμ => by simpa using hca m μ hμ) β χ hL.swap
  simp only [Fin.val_zero, pow_zero, one_mul] at hs
  refine ⟨?_, ?_⟩
  · unfold zmodNnrealDef_14 aux_sym_5829
    rw [aux_sym_7494, ← hs, ← hw, aux_sym_7494]
  · rw [hw]
    exact (AuxNs4970.aux_lem_15142 hL.swap β χ).swap

theorem eq_of_zmod_lem_116 (ha : AuxNs5949 n a) (hb : AuxNs5949 n b) (hc : AuxNs5949 n c) (he : AuxNs5949 n e)
    (hca : ∀ i, ∀ μ ∈ aux_decl_165 p, c i μ ≤ a i μ) (h_step_42796 : ∀ i, ∀ μ ∈ aux_decl_165 p, e i μ ≤ b i μ)
    {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) {v w : OnePoint (ZMod p)} (hvw : v ≠ w) :
    aux_sym_6129 (zmodNnrealDef_14 S n a c E₁ E₂ v) (zmodNnrealDef_14 S n b e E₁ E₂ w) = aux_decl_156 p n a e + aux_decl_156 p n c b := by
  obtain ⟨h₁, hU⟩ := eq_of_zmod_lem_211 S ha hc hca hE hvw
  obtain ⟨h₂, -⟩ := eq_of_zmod_lem_211 S hb he h_step_42796 hE (Ne.symm hvw)
  have fix : ∀ {d : ℕ → ℝ → ℝ≥0} {X : aux_sym_1797 → ZMod (p ^ n)}, AuxNs5949 n d → AuxNs2909 X →
      AuxNs3846 (zmodPrimeNnrealDef_6 S n d X) ∧ aux_sym_34 X (zmodPrimeNnrealDef_6 S n d X) := fun hd hX => (S.aux_lem_5543 hX).2 _ (aux_sym_6999 S hd)
  have hae : AuxNs3846 (zmodPrimeNnrealDef_6 S n a (aux_sym_4010 E₁ E₂ v) ⊞₂ zmodPrimeNnrealDef_6 S n e (aux_sym_4010 E₁ E₂ v)) :=
    ((S.aux_lem_5543 hU.aux_decl_90).2 _ (Cone.box (aux_sym_6999 S ha) (aux_sym_6999 S he))).1
  rw [h₁, h₂, aux_sym_7494 (zmodPrimeNnrealDef_6 S n b _),
    (dist_eq_lem_155 hU.aux_lem_150 (fix ha hU.aux_decl_90).1 (fix he hU.aux_decl_90).1 hae (fix ha hU.aux_decl_90).2 (fix he hU.aux_decl_90).2
      (fix hc hU.snd).2 (fix hb hU.snd).2).2.1, aux_eq_lem_13245 S ha he hU.aux_decl_90, aux_eq_lem_13245 S hc hb hU.snd]

theorem eq_of_zmod_lem_200 (ha : AuxNs5949 n a) (hb : AuxNs5949 n b) (hc : AuxNs5949 n c) (he : AuxNs5949 n e)
    {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (v : OnePoint (ZMod p)) :
    zmodNnrealDef_14 S n (a + b) (c + e) E₁ E₂ v = zmodNnrealDef_14 S n a c E₁ E₂ v ⊞₂ zmodNnrealDef_14 S n b e E₁ E₂ v := by
  obtain ⟨hL, -, -⟩ := aux_lem_14401 (p := p) hE v
  obtain ⟨ℒ, h_step_50765, h₁, h₂⟩ := Order.aux_mem_lem_2080 S hL
  unfold zmodNnrealDef_14 aux_sym_5829
  rw [aux_eq_lem_14879 S ha hb hL.aux_decl_90, aux_eq_lem_14879 S hc he hL.snd]
  exact AuxNs2796.AuxNs938.aux_sym_6586 h_step_50765 (h₁ _ (aux_sym_6999 S ha)) (h₁ _ (aux_sym_6999 S hb)) (h₂ _ (aux_sym_6999 S hc))
    (h₂ _ (aux_sym_6999 S he))

theorem zmod_eq_lem_187 (ha : AuxNs5949 n a) {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (v : OnePoint (ZMod p)) :
    zmodNnrealDef_14 S n a a E₁ E₂ v = zmodNnrealDef_14 S n a a E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) := by
  have h0 : aux_sym_4010 (p := p) E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) = E₁ := by
    funext ω; simp [aux_sym_4010]
  have h_step_51736 : aux_sym_8286 (p := p) E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) = E₂ := rfl
  unfold zmodNnrealDef_14 aux_sym_5829
  rw [h0, h_step_51736]
  rcases v with _ | v
  · exact aux_sym_7494 _ _
  · have hs := zmod_lem_72 S ha ha 0 (fun m μ _ => by simp) 1 (v.val : ZMod (p ^ n)) hE
    simp only [Fin.val_zero, pow_zero, one_mul, Units.val_one] at hs
    simpa [aux_sym_4010, aux_sym_8286] using hs

theorem zmod_lem_153 (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) (h : ∀ m, ∀ μ ∈ aux_decl_165 p, a (m + 1) μ ≤ c m μ)
    {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) {v v' : ℤ} (aux_sym_6589 : (v : ZMod p) = v') :
    zmodPrimeNnrealDef_6 S n a (fun ω => E₁ ω + (v : ZMod (p ^ n)) * E₂ ω) ⊞₂ zmodPrimeNnrealDef_6 S n c E₂ =
      zmodPrimeNnrealDef_6 S n a (fun ω => E₁ ω + (v' : ZMod (p ^ n)) * E₂ ω) ⊞₂ zmodPrimeNnrealDef_6 S n c E₂ := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub v v' p).1 aux_sym_6589
  have hs := zmod_lem_72 S ha hc 1 (by simpa using h) 1 (k : ZMod (p ^ n))
    (AuxNs4970.of_zmod_lem_22 hE (v : ZMod (p ^ n)))
  rw [← hs]
  congr 2
  funext ω
  have hv' : v' = v + p * k := by linarith
  rw [hv']
  push_cast
  simp only [Fin.val_one, pow_one, Units.val_one, one_mul]
  ring

end aux_sym_9833.Cone
