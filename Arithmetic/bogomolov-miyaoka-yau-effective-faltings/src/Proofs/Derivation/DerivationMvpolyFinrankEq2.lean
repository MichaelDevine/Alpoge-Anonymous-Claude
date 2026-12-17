module
public import Proofs.Derivation.DerivationMvpolyIdealEq2
public import Proofs.NumberField.NumberFieldMvpolyFinrankEq13
public import Proofs.Valuation.ValuationDerivationMvpolyEq3
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyNeZero11
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial Module aux_sym_5167.AuxNs3151 aux_sym_5167.V.aux_sym_7037

namespace AuxNs1304

variable {k : Type} [Field k] {r : ℕ}

private theorem aeval_eq_of_mvpoly_lem_114 {R T σ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : σ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

private theorem aeval_sum_of_mvpoly_lem_5 {L : Type} [Field L] [Algebra k L] {M : ℕ} {c : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hc : ∀ l, (c l).IsHomogeneous M) (b : Fin (r + 1)) {x : Fin (r + 1) → L} (hb : x b ≠ 0)
    (h_step_3470 : auxDef_5937 M c ∅ b x x = 0) (y : Fin (r + 1) → L) :
    auxDef_5937 M c ∅ b x y =
      ∑ l, aeval (fun j => x j / x b) (c l) * ((y l * x b - x l * y b) / x b ^ 2) := by
  have hx : x = x b • fun j => x j / x b := funext fun j => by
    simp only [Pi.smul_apply, smul_eq_mul]; field_simp
  have aux_sym_398 : ∀ l, aeval x (c l) = x b ^ M * aeval (fun j => x j / x b) (c l) := fun l => by
    conv_lhs => rw [hx]
    exact aeval_eq_of_mvpoly_lem_114 (hc l) _ _
  simp only [auxDef_5937, Finset.notMem_empty, if_false, mul_one] at h_step_3470 ⊢
  rw [div_eq_zero_iff, or_iff_left (pow_ne_zero _ hb)] at h_step_3470
  simp only [aux_sym_398] at h_step_3470 ⊢
  have h_step_17129 : ∑ l, aeval (fun j => x j / x b) (c l) * x l = 0 := by
    have : ∑ l, x b ^ M * aeval (fun j => x j / x b) (c l) * x l =
        x b ^ M * ∑ l, aeval (fun j => x j / x b) (c l) * x l := by
      rw [Finset.mul_sum]; simp only [mul_assoc]
    rw [this, mul_eq_zero, or_iff_right (pow_ne_zero _ hb)] at h_step_3470
    exact h_step_3470
  have hsplit : ∑ l, aeval (fun j => x j / x b) (c l) * ((y l * x b - x l * y b) / x b ^ 2) =
      (∑ l, aeval (fun j => x j / x b) (c l) * y l) / x b -
        y b / x b ^ 2 * ∑ l, aeval (fun j => x j / x b) (c l) * x l := by
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    field_simp
  rw [hsplit, h_step_17129, mul_zero, sub_zero, Finset.sum_div]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  field_simp
  ring

private theorem of_mvpoly_lem_94 {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (hρ : AuxNs70 ρ) {L : Type}
    [Field L] [Algebra k L] {x y : Fin (r + 1) → L} (h : AuxNs332 ρ x y) {b : Fin (r + 1)} (hb : x b ≠ 0) :
    AuxNs332 ρ (fun j => x j / x b) (fun l => (y l * x b - x l * y b) / x b ^ 2) := by
  obtain ⟨hx0, hx⟩ := h
  have hsx : (fun j => x j / x b) = (x b)⁻¹ • x := funext fun j => by
    simp only [Pi.smul_apply, smul_eq_mul]; field_simp
  refine ⟨fun h0 => hb ?_, fun i => ?_⟩
  · have := congrFun h0 b
    simpa [hb] using this
  obtain ⟨e, he⟩ := hρ i
  have h_step_15736 : ∑ l, x l * aeval x (pderiv l (ρ i)) = e * aeval x (ρ i) := by
    have := congrArg (aeval x) he.sum_X_mul_pderiv
    simpa [map_sum, nsmul_eq_mul] using this
  refine ⟨?_, ?_⟩
  · rw [hsx, aeval_eq_of_mvpoly_lem_114 he, (hx i).1, mul_zero]
  · have hd : ∀ l, (pderiv l (ρ i)).IsHomogeneous (e - 1) := fun l => he.pderiv (i := l)
    have hs : ∀ l, aeval (fun j => x j / x b) (pderiv l (ρ i)) = (x b)⁻¹ ^ (e - 1) * aeval x (pderiv l (ρ i)) :=
      fun l => by rw [hsx, aeval_eq_of_mvpoly_lem_114 (hd l)]
    simp only [hs]
    have h1 := (hx i).2
    have h2 : ∑ l, x l * aeval x (pderiv l (ρ i)) = 0 := by rw [h_step_15736, (hx i).1, mul_zero]
    have : ∑ l, (y l * x b - x l * y b) / x b ^ 2 * ((x b)⁻¹ ^ (e - 1) * aeval x (pderiv l (ρ i))) =
        (x b)⁻¹ ^ (e - 1) / x b * ∑ l, y l * aeval x (pderiv l (ρ i)) -
          (x b)⁻¹ ^ (e - 1) * y b / x b ^ 2 * ∑ l, x l * aeval x (pderiv l (ρ i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      field_simp
    rw [this, h1, h2, mul_zero, mul_zero, sub_zero]

private theorem aux_eq_lem_6789 {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : AuxNs3590 ρ) {L : Type}
    [Field L] [Algebra k L] {o : Fin (r + 1)} {x : Fin (r + 1) → L} (hx : ω.auxDef_5983 o x) (a : Fin ω.g) (D : L → L) :
    ω.aux_sym_42 a o x D = auxDef_5937 ω.M (ω.c a o) ∅ o x (fun l => D (x l)) := by
  simp [AuxNs3590.aux_sym_42, auxDef_5937, hx.2.1]

private theorem aeval_eq_of_derivation_lem_3 {L : Type} [Field L] [Algebra k L] (D : Derivation k L L) (x : Fin (r + 1) → L)
    (p : MvPolynomial (Fin (r + 1)) k) : D (aeval x p) = ∑ l, D (x l) * aeval x (pderiv l p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, Finset.mul_sum, pderiv_X,
      Pi.single_apply, map_add, mul_add, Finset.sum_add_distrib]
    simp [apply_ite, mul_comm, mul_left_comm]

private theorem of_derivation_aeval_lem_3 {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {L : Type} [Field L] [Algebra k L]
    {x : Fin (r + 1) → L} (hx : x ≠ 0) (h : ∀ i, aeval x (ρ i) = 0) (D : Derivation k L L) :
    AuxNs332 ρ x (fun l => D (x l)) :=
  ⟨hx, fun i => ⟨h i, by rw [← aeval_eq_of_derivation_lem_3, h i, map_zero]⟩⟩

end AuxNs1304

open AuxNs1304 in
theorem aux_lem_2398 : AuxNs1304 := by
  intro h_step_20385 hT G G' aux_sym_5952 h_step_14103 h_step_40647 h_step_15592 S hΛ K _ _ o ζ hζ g m n θ ρ₁ law hθ hex hmn h_step_44265 h_step_45035 h_step_38953 hls h_step_25479
  classical
  have hG : aux_sym_8606 G := aux_sym_5952.1
  have h_step_51950 : Lift G G' := AuxNs156.lift (i := 0) aux_sym_5952
  have hint : ∀ {L : Type} [Field L] (y : Fin (S.r + 1) → L), y ≠ 0 → InteriorInternal S.ω.Λ y := fun y hy => by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hy
    exact ⟨b, hΛ b, hb⟩
  have aux_sym_5944 : ∀ y : Fin (S.r + 1) → S.E, y ≠ 0 → (∀ i, aeval y (ρ₁ i) = 0) → ∃ P : S.G.AuxStruct13 S.E, P.AuxNs346 y :=
    fun y hy0 hy => AuxNs3590.AuxStruct13.aux_sym_4080 S.homogeneous ((aeval_iff_lem S hΛ h_step_44265 h_step_45035 hy0).2 hy) (hint y hy0)
  have h_step_29389 : ∀ i, (ρ₁ i).totalDegree ≤ g := fun i => by
    obtain ⟨q, hq, he⟩ := h_step_38953 i
    rw [← he]
    exact (AuxNs6300.mvpoly_le_lem_112 θ q).trans hq.1
  have h_step_9504 : ∀ j l, (law j l).totalDegree ≤ g := fun j l => by
    obtain ⟨q, hq, he⟩ := hls j l
    rw [← he]
    exact (mvpoly_aeval_le_lem_29 θ q).trans hq.1
  obtain ⟨c, h_step_34580, hcb⟩ := h_step_40647 S g m n ρ₁ law hΛ h_step_44265 aux_sym_5944 (fun P Q x y _ _ hP hQ => h_step_25479 P Q x y hP hQ) hmn h_step_29389
    h_step_9504
  set A := G^[2] g with hA
  have h_step_5078 : G g + 2 ≤ A := hG.aux_le_lem_2123 (G g)
  have hgA : g + 2 ≤ A := (hG.aux_le_lem_2123 g).trans (hG.aux_le_lem_2123 (G g) |>.trans' (by omega))
  have hA2 : (2 : ℝ) ≤ A := by exact_mod_cast (by omega : 2 ≤ A)
  have hfin : finrank ℚ S.k ≤ g := finrank_le_lem hθ hex
  have h_step_47391 : S.r ≤ g := by omega
  have hsum := aux_sym_5031 hG h_step_14103.2.2.2.2.2.2.1 hθ hex hmn h_step_38953 hls
  have hc1 : ∀ i b l, aux_decl_970 (c i b l) ≤ (A : ℝ) ^ (A + 13) := fun i b l => by
    refine (hcb i b l).2.trans ?_
    calc (G g : ℝ) * _ ≤ (G g : ℝ) * (A : ℝ) ^ (A + 12) := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
      _ ≤ (A : ℝ) * (A : ℝ) ^ (A + 12) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : G g ≤ A)) (by positivity)
      _ = (A : ℝ) ^ (A + 13) := by ring
  obtain ⟨c', h_step_20533, h_step_25393, h_step_15449⟩ :=
    mvpoly_finrank_ne_zero_of_number_field_lem c (G g) ((A : ℝ) ^ (A + 13)) (by positivity) (fun i b l => (hcb i b l).1) hc1
  set g₂ := G^[5] g with hg₂
  have aux_sym_9466 : A ≤ G^[4] g := hG.aux_sym_3857 (by norm_num) le_rfl
  have aux_sym_4200 : A + A + 15 ≤ G^[4] g := by
    have h1 : A + A ≤ G^[3] g := hG.aux_sym_266 (i := 2) le_rfl le_rfl
    have h2 : 15 ≤ G^[3] g := le_trans (by norm_num) (hG.up (hG.aux_le_lem_4309 g) (by norm_num : 2 ≤ 3))
    exact hG.aux_sym_266 (i := 3) h1 h2
  have aux_sym_5406 : A ^ (A + A + 15) ≤ g₂ := hG.aux_sym_32 (i := 4) aux_sym_9466 aux_sym_4200
  have h_step_42578 : A ≤ g₂ := hG.aux_sym_3857 (by norm_num) le_rfl
  have h_step_22618 : ∀ i b l, aux_decl_970 (c' i b l) ≤ g₂ := fun i b l => by
    refine (h_step_25393 i b l).trans ?_
    have aux_sym_4352 : ((S.r + 2 : ℕ) : ℝ) ≤ A := by exact_mod_cast (by omega : S.r + 2 ≤ A)
    have aux_sym_7803 : ((G g + 2 : ℕ) : ℝ) ^ (S.r + 1) ≤ (A : ℝ) ^ A :=
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast h_step_5078) _).trans
        (pow_le_pow_right₀ (by linarith) (by omega))
    have hf : (A : ℝ) ^ (A + 13) + finrank ℚ S.k ≤ (A : ℝ) ^ (A + 14) := by
      have : (finrank ℚ S.k : ℝ) ≤ (A : ℝ) ^ (A + 13) :=
        (by exact_mod_cast (by omega : finrank ℚ S.k ≤ A) : (finrank ℚ S.k : ℝ) ≤ A).trans
          (le_self_pow₀ (by linarith) (by omega))
      calc _ ≤ 2 * (A : ℝ) ^ (A + 13) := by linarith
        _ ≤ (A : ℝ) * (A : ℝ) ^ (A + 13) := mul_le_mul_of_nonneg_right hA2 (by positivity)
        _ = _ := by ring
    calc ((S.r : ℝ) + 2) * ((G g : ℝ) + 2) ^ (S.r + 1) * ((A : ℝ) ^ (A + 13) + finrank ℚ S.k)
        ≤ (A : ℝ) * (A : ℝ) ^ A * (A : ℝ) ^ (A + 14) := by
          push_cast at aux_sym_4352 aux_sym_7803
          gcongr
      _ = (A : ℝ) ^ (A + A + 15) := by ring
      _ ≤ g₂ := by exact_mod_cast aux_sym_5406
  have h_step_28006 : ∀ i b l, (c' i b l).totalDegree ≤ g₂ := fun i b l =>
    (h_step_20533 i b l).totalDegree_le.trans (by omega)
  obtain ⟨N, aux_sym_6804, hN⟩ := h_step_15592 g₂ S.k θ S.r hθ (by
    obtain ⟨H, h_step_8519, h_step_53716, h_step_29811⟩ := hex
    exact ⟨H, h_step_8519, AuxNs6300.aux_sym_6714 (by omega) h_step_53716, h_step_29811⟩) (by omega)
  have h_step_45803 : (N : S.k) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_6804
  obtain ⟨κ, μ, h_step_15407⟩ := alg_hom_aeval_eq_zero_of_mvpoly_lem_2 h_step_20385 hT S hΛ hζ h_step_44265 h_step_45035 h_step_34580
  let c'' : Fin (S.r + 1) → Fin (S.r + 1) → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k :=
    fun i b l => C (N : S.k) * c' i b l
  have aux_sym_1515 : ∀ (L : Type) [Field L] [Algebra S.k L] (x y : Fin (S.r + 1) → L) i b, x b ≠ 0 →
      auxDef_5937 (G g + 1) (c'' i b) ∅ b x y = algebraMap S.k L N *
        ∑ l, aeval (fun j => x j / x b) (c i b l) * ((y l * x b - x l * y b) / x b ^ 2) := by
    intro L _ _ x y i b hb
    rw [← h_step_15449 L x y i b hb]
    simp only [auxDef_5937, c'', map_mul, aeval_C, Finset.notMem_empty, if_false, mul_one]
    rw [← mul_div_assoc, Finset.mul_sum]
    simp only [mul_assoc]
  have hν : ∀ (L : Type) [Field L] [Algebra S.k L] (x y : Fin (S.r + 1) → L) b, AuxNs332 ρ₁ x y → x b ≠ 0 → ∀ i,
      auxDef_5937 (G g + 1) (c'' i b) ∅ b x y =
        ∑ a, algebraMap S.k L (N * κ i a) * auxDef_5937 S.ω.M (S.ω.c a b) ∅ b x y := by
    intro L _ _ x y b h hb i
    have hS := aux_lem_31654 S h_step_45035 h
    have h_step_3470 : ∀ a, auxDef_5937 S.ω.M (S.ω.c a b) ∅ b x x = 0 := fun a => by
      have := S.ω.aux_sym_931 L x (fun i => (hS.2 i).1) (hint x hS.1) a b hb
      rwa [hΛ b] at this
    obtain ⟨h1, -⟩ := h_step_15407 L _ _ b (of_mvpoly_lem_94 h_step_44265 h hb) (div_self hb) (by ring)
    rw [aux_sym_1515 L x y i b hb, h1 i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [aeval_sum_of_mvpoly_lem_5 (S.ω.homogeneous a b) b hb (h_step_3470 a) y, map_mul, map_natCast]
    ring
  have hω : ∀ (L : Type) [Field L] [Algebra S.k L] (x y : Fin (S.r + 1) → L) b, AuxNs332 ρ₁ x y → x b ≠ 0 → ∀ a,
      auxDef_5937 S.ω.M (S.ω.c a b) ∅ b x y =
        ∑ i, algebraMap S.k L (μ a i / N) * auxDef_5937 (G g + 1) (c'' i b) ∅ b x y := by
    intro L _ _ x y b h hb a
    have hS := aux_lem_31654 S h_step_45035 h
    have h_step_3470 : auxDef_5937 S.ω.M (S.ω.c a b) ∅ b x x = 0 := by
      have := S.ω.aux_sym_931 L x (fun i => (hS.2 i).1) (hint x hS.1) a b hb
      rwa [hΛ b] at this
    obtain ⟨-, h2⟩ := h_step_15407 L _ _ b (of_mvpoly_lem_94 h_step_44265 h hb) (div_self hb) (by ring)
    rw [aeval_sum_of_mvpoly_lem_5 (S.ω.homogeneous a b) b hb h_step_3470 y, h2 a]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [aux_sym_1515 L x y i b hb, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ h_step_45803]
  let ω₁ : AuxNs3590 ρ₁ :=
    { M := G g + 1
      g := S.r + 1
      c := c''
      Λ := fun _ => ∅
      homogeneous := fun a b l => (h_step_20533 a b l).C_mul _
      unit := fun _ _ _ _ _ _ _ _ l hl => absurd hl (Finset.notMem_empty l)
      aux_sym_931 := fun L _ _ x _ _ a b hb => by
        show auxDef_5937 (G g + 1) (c'' a b) ∅ b x x = 0
        rw [aux_sym_1515 L x x a b hb]
        simp
      glue := fun L _ _ x y h _ a b b' hb hb' => by
        show auxDef_5937 (G g + 1) (c'' a b) ∅ b x y = auxDef_5937 (G g + 1) (c'' a b') ∅ b' x y
        rw [hν L x y b h hb a, hν L x y b' h hb' a]
        refine Finset.sum_congr rfl fun a' _ => ?_
        have hS := aux_lem_31654 S h_step_45035 h
        have := S.ω.glue L x y hS (hint x hS.1) a' b b' hb hb'
        rw [hΛ b, hΛ b'] at this
        rw [this] }
  have h_step_206 : ∀ {L : Type} [Field L] [Algebra S.k L] {o' : Fin (S.r + 1)} {x : Fin (S.r + 1) → L},
      ω₁.auxDef_5983 o' x → S.ω.auxDef_5983 o' x ∧ x ≠ 0 := fun {L} _ _ {o'} {x} hx => by
    have hx0 : x ≠ 0 := fun h0 => by simpa [h0] using hx.2.1
    exact ⟨⟨hΛ o', hx.2.1, (aeval_iff_lem S hΛ h_step_44265 h_step_45035 hx0).2 hx.2.2⟩, hx0⟩
  have h_step_709 : ∀ (L : Type) [Field L] [Algebra S.k L] (o' : Fin (S.r + 1)) (x : Fin (S.r + 1) → L),
      ω₁.auxDef_5983 o' x → ∀ D : Derivation S.k L L,
      (∀ i, ω₁.aux_sym_42 i o' x D = ∑ a, algebraMap S.k L (N * κ i a) * S.ω.aux_sym_42 a o' x D) ∧
      ∀ a, S.ω.aux_sym_42 a o' x D = ∑ i, algebraMap S.k L (μ a i / N) * ω₁.aux_sym_42 i o' x D := by
    intro L _ _ o' x hx D
    obtain ⟨hxS, hx0⟩ := h_step_206 hx
    have ht := of_derivation_aeval_lem_3 hx0 hx.2.2 D
    have hb : x o' ≠ 0 := by rw [hx.2.1]; exact one_ne_zero
    refine ⟨fun i => ?_, fun a => ?_⟩
    · rw [aux_eq_lem_6789 ω₁ hx, hν L x _ o' ht hb i]
      simp only [aux_eq_lem_6789 S.ω hxS]
    · rw [aux_eq_lem_6789 S.ω hxS, hω L x _ o' ht hb a]
      exact Finset.sum_congr rfl fun i _ =>
        congrArg (fun t => algebraMap S.k L (μ a i / N) * t) (aux_eq_lem_6789 ω₁ hx i D).symm
  have h_step_26873 : ω₁.aux_decl_392 := fun L _ _ o' x hx D hD l =>
    S.spanning L o' x (h_step_206 hx).1 D (fun a => by rw [(h_step_709 L o' x hx D).2 a]; simp [hD]) l
  have hclosed : ω₁.aux_sym_223 := fun L _ _ o' x hx i D D' => by
    have aux_sym_2955 : ∀ (E : Derivation S.k L L) (u : S.k) (t : L), E (algebraMap S.k L u * t) = algebraMap S.k L u * E t :=
      fun E u t => by rw [← Algebra.smul_def, E.map_smul, Algebra.smul_def]
    rw [(h_step_709 L o' x hx D').1 i, (h_step_709 L o' x hx D).1 i, (h_step_709 L o' x hx ⁅D, D'⁆).1 i, map_sum, map_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [aux_sym_2955, aux_sym_2955, ← mul_sub, S.closed L o' x (h_step_206 hx).1 a D D']
  obtain ⟨G₁, e, h_step_31224, he⟩ := mvpoly_iff_lem_5 S hΛ h_step_44265 h_step_45035 law h_step_25479 ω₁ (fun _ => rfl) (fun a a' => N * κ a a')
    (fun L _ _ o' x hx a D => (h_step_709 L o' x hx D).1 a)
  have hgen : ω₁.intermediateFieldMvpolyAevalDef o ζ := by
    obtain ⟨⟨-, h_step_16860, h_step_52930⟩, hadj, aux_sym_2720⟩ := hζ
    have aux_sym_4691 : ζ ≠ 0 := fun h0 => by simp [h0] at h_step_16860
    refine ⟨⟨rfl, h_step_16860, (aeval_iff_lem S hΛ h_step_44265 h_step_45035 aux_sym_4691).1 h_step_52930⟩, hadj, fun L _ _ P q m' hq aux_sym_2439 => ?_⟩
    exact aux_sym_2720 L ⟨P.1, (aeval_iff_lem S hΛ h_step_44265 h_step_45035 P.1.rep_nonzero).2 P.2.1, hint _ P.1.rep_nonzero⟩ q m' hq aux_sym_2439
  have h_step_47354 : ∀ {x : ℕ}, x ≤ A → x ≤ G' g := fun hx => h_step_51950.le (i := 2) hx (by norm_num)
  refine ⟨ω₁, G₁, e, h_step_26873, hclosed, fun _ => rfl, ⟨hθ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hgen, he⟩
  · obtain ⟨H, h_step_8519, h_step_53716, h_step_29811⟩ := hex
    exact ⟨H, h_step_8519, AuxNs6300.aux_sym_6714 (h_step_47354 (by omega)) h_step_53716, h_step_29811⟩
  · simpa using h_step_47354 (by omega)
  · exact h_step_47354 (by omega)
  · exact h_step_47354 (x := G g + 1) (by omega)
  · exact h_step_47354 (x := S.r + 1) (by omega)
  · intro i
    obtain ⟨q, hq, he⟩ := h_step_38953 i
    exact ⟨q, AuxNs6300.aux_sym_6714 (h_step_47354 (by omega)) hq, he⟩
  · intro a b l
    obtain ⟨q, hq, he⟩ := hN (c' a b l) (h_step_28006 a b l) (h_step_22618 a b l)
    exact ⟨q, AuxNs6300.aux_sym_6714 (h_step_51950.le (i := 6) le_rfl (by norm_num)) hq, he⟩
  · exact h_step_31224 (fun P => ∃ q, aux_sym_388 g q ∧ aeval (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (C θ) X) q = P) hls

end AuxNs3019.AuxNs3294
