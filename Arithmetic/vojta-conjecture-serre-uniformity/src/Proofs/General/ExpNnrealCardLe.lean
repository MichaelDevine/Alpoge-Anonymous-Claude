import Proofs.General.AuxLemmas597
import Proofs.General.CardLe3
import Proofs.General.AuxLemmas511

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178 zmodDef_125)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387)

namespace AuxNs5493

variable {A : AuxStruct6} {n : ℕ}

theorem aux_le_lem_4394 (L : aux_sym_1884 A n) : 0 ≤ L.ε := by
  unfold aux_sym_1884.ε
  positivity

theorem aux_sym_3746 {L : aux_sym_1884 A n} (hL : L.AuxNs220) : 0 ≤ L.h := by
  have aux_sym_5952 : 0 ≤ L.J := by
    have hx : (0 : ℝ) ≤ L.x := (Nat.cast_nonneg L.U).trans hL.size.2.2.2
    have hH : (0 : ℝ) ≤ L.H := zero_le_one.trans hL.size.2.2.1
    exact (mul_nonneg (by positivity) (add_nonneg hH hx)).trans hL.size.1
  unfold aux_sym_1884.h
  positivity

theorem aux_le_lem_9047 {L : aux_sym_1884 A n} (hL : L.AuxNs220) : 0 ≤ L.μ₁ :=
  (by positivity : (0 : ℝ) ≤ (L.U : ℝ) ^ 15 * L.J ^ 2).trans hL.aux_sym_5341.2.2.1

theorem of_nnreal_lem_241 (S : AuxNs218 A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    {Z : 𝒜 → auxDef_263} {w : σ → 𝒜 → A.AuxStruct4} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e e' p p' m m' : ℝ}
    (h : S.AuxNs5071 Z w a y e p m) (he : e ≤ e') (hp : p' ≤ p) (hm : m ≤ m') :
    S.AuxNs5071 Z w a y e' p' m' := by
  unfold AuxNs218.AuxNs5071 AuxNs218.AuxNs6603 AuxNs218.AuxNs4076 at *
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans (mul_le_mul_of_nonneg_right hm (zero_le_one.trans A.aux_sym_10455)),
    fun P hP h_step_55255 => ⟨(hq P hP h_step_55255).1, fun E hE => ((hq P hP h_step_55255).2 E ?_).trans he⟩⟩
  unfold zmodDef_125 at *
  exact ⟨hE.1, hE.2.trans hp⟩

theorem mono {L : aux_sym_1884 A n} (hL : L.AuxNs220) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.AuxStruct4} {a : σ × Fin n → ℝ≥0} {D D' : ℝ} {c c' : ℕ}
    (h : L.Lift z w a D c) (hD : D + c * L.h ≤ D' + c' * L.h) (hc : c ≤ c') :
    L.Lift z w a D' c' := by
  intro Z aux_sym_5944
  obtain ⟨y, ⟨aux_sym_10730, h_step_42991, aux_sym_8322⟩, hr⟩ := h Z aux_sym_5944
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  exact ⟨y, ⟨aux_sym_10730, h_step_42991, aux_sym_8322.trans hD⟩, of_nnreal_lem_241 _ hr (mul_le_mul_of_nonneg_right hc' (aux_le_lem_4394 L))
    le_rfl (mul_le_mul_of_nonneg_right hc' (aux_le_lem_9047 hL))⟩

theorem aux_sym_256 (hp : AuxNs2398) (L : aux_sym_1884 A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.AuxStruct4) (hw : ∀ P, AuxNs6901 P w) :
    L.Lift z w 0 0 0 := by
  classical
  intro Z _
  refine ⟨0, ⟨AuxStruct6.AuxNs1526.aux_sym_256, aux_sym_10033.AuxNs2652.mono aux_sym_1256.AuxNs6519.aux_lem_8914 (Nat.zero_le _),
    by simp [A.aux_lem_13119]⟩, ?_⟩
  unfold AuxNs218.AuxNs5071 AuxNs218.AuxNs6603 AuxNs218.AuxNs4076
  refine ⟨∅, by simp, fun P hP _ => ⟨hw P, fun E hE => ?_⟩⟩
  have aux_sym_2202 := ((hp L.S P w E hP (hw P) hE.1).metric 0 0).2.1
  have h0 : aux_sym_1573 L.S (0 : σ × Fin n → ℝ≥0) 0 = 0 := by simp [aux_sym_1573, aux_decl_973]
  rw [h0, aux_iff_lem_479] at aux_sym_2202
  have h_step_23599 : A.auxDef_6224 P 0 = 0 := aux_iff_lem_479.1 (by rw [AuxStruct6.aux_eq_lem_7953]; exact aux_iff_lem_479.2 rfl)
  rw [aux_sym_2202, h_step_23599, dist_self]
  simp

theorem aux_sym_6674 (hp : AuxNs2398) {L : aux_sym_1884 A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.AuxStruct4} {a : σ × Fin n → ℝ≥0} {D : ℝ}
    {c : ℕ} (h : L.Lift z w a D c) {τ : Type} [Fintype τ] (f : τ → σ) (hf : Function.Injective f)
    (ha : ∀ q, q.1 ∉ Set.range f → a q = 0) :
    L.Lift z (w ∘ f) (fun q => a (f q.1, q.2)) D c := by
  classical
  intro Z aux_sym_5944
  obtain ⟨y, hy, hr⟩ := h Z aux_sym_5944
  refine ⟨y, hy, ?_⟩
  unfold AuxNs218.AuxNs5071 AuxNs218.AuxNs6603 AuxNs218.AuxNs4076 at *
  obtain ⟨B, hB, hq⟩ := hr
  refine ⟨B, hB, fun P hP h_step_55255 => ⟨(hq P hP h_step_55255).1.comp f hf, fun E hE => ?_⟩⟩
  rw [← ((hp L.S P w E hP (hq P hP h_step_55255).1 hE.1).sub f a _ hf (fun _ _ => rfl) ha).2]
  exact (hq P hP h_step_55255).2 E hE

theorem aux_decl_459 (hm : nnrealDef_185) {L : aux_sym_1884 A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.AuxStruct4} {a : σ × Fin n → ℝ≥0} {D : ℝ}
    {c : ℕ} (h : L.Lift z w a D c) {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜 → 𝒜')
    (z' : 𝒜' → ℝ) (w' : σ → 𝒜' → A.AuxStruct4) (hf : Function.Injective f) (hz : z' ∘ f = z)
    (hw : ∀ α v, aux_sym_198 w' α v = aux_sym_198 w α (v ∘ f)) : L.Lift z' w' a D c := by
  classical
  intro Z' hZ'
  have aux_sym_5944 : AuxNs6477 (Z' ∘ f) z 0 := by
    have := aux_sym_5167.E.aux_lem_24737.1 Z' z' 0 hZ' ⟨f, hf⟩
    rwa [show ((⟨f, hf⟩ : 𝒜 ↪ 𝒜') : 𝒜 → 𝒜') = f from rfl, hz] at this
  obtain ⟨y, hy, hr⟩ := h _ aux_sym_5944
  refine ⟨y, hy, ?_⟩
  unfold AuxNs218.AuxNs5071 AuxNs218.AuxNs6603 at *
  obtain ⟨B, hB, hq⟩ := hr
  refine ⟨B, hB, fun P hP h_step_55255 => ?_⟩
  have off : aux_sym_10349 (auxDef_1178 1 (Z' ∘ f)) (aux_sym_387 (fun v => v ∘ f) Z') 0 := by
    change aux_sym_1256.aux_sym_297 (fun ω => ∃ α, Z' (f α) ω ≠ Z' (f α) ω) ≤ 0
    simp [aux_sym_1256.aux_sym_297]
  have aux_sym_5285 : aux_sym_7624 (fun v : 𝒜' → ℤ => v ∘ f) w w' :=
    ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend f u 0, funext fun α => hf.extend_apply u 0 α⟩⟩, hw⟩
  simpa using (hm L.S P _ w a y _ _ hP (hq P hP h_step_55255)).carry Z' _ w' 1 0 (fun α => aux_sym_5944.1 α) off aux_sym_5285

theorem aux_lem_485 (hf : AuxNs182) (hb : AuxNs6484) {L : aux_sym_1884 A n} (hL : L.AuxNs220) (z : ℝ)
    (hz : L.x ≤ z) (hB : L.Base z) (j : Fin n) :
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1) (Pi.single ((), j) 1) 0 1 := by
  intro Z aux_sym_5944
  obtain ⟨y, R, ⟨aux_sym_10730, -, hy⟩, hr⟩ := hB j Z aux_sym_5944
  have hπ : 0 < L.π := hL.aux_sym_10912.1
  have aux_sym_9871 : L.S.AuxStruct302 Z L.π := by
    have h2 : (2 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by
      have h1 : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.aux_sym_9825.1
      have h3 : (1 : ℝ) ≤ L.N := by exact_mod_cast hL.aux_sym_10912.2.2.2.2.1
      have h4 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
      nlinarith
    have hle : 2 * (Fintype.card Unit : ℝ) * Real.exp (n * L.S.aux_sym_8911 - L.x) ≤ L.π := by
      rw [Fintype.card_unit, Nat.cast_one, mul_one]
      exact (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans hL.aux_sym_10912.2.2.1
    intro P hP
    obtain ⟨E, hE⟩ := (hb Z (fun _ => z) L.x aux_sym_5944).1 L.S (fun _ => hz) P hP
    unfold zmodDef_125 at *
    exact ⟨E, hE.1, hE.2.trans hle⟩
  have hrep : L.S.AuxNs5071 Z (fun _ _ : Unit => 1) ((1 : ℝ≥0) • Pi.single ((), j) 1) y
      ((1 : ℝ≥0) * (L.ε / 2)) (90 * L.π) (L.μ₁ / 2) := by
    rw [one_smul, NNReal.coe_one, one_mul]
    exact of_nnreal_lem_241 _ hr le_rfl (by linarith) le_rfl
  have hD : A.D y ≤ (1 : ℝ≥0) * (0 + ((1 : ℕ) : ℝ) * L.h) := by
    simp only [NNReal.coe_one, Nat.cast_one, one_mul, zero_add]
    linarith [aux_sym_3746 hL]
  have off : aux_sym_10349 (auxDef_1178 1 (aux_sym_387 id Z)) Z L.π := by
    change aux_sym_1256.aux_sym_297 (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ L.π
    simpa [aux_sym_1256.aux_sym_297] using hπ.le
  have hsum : ∑ q, ((Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) q : ℝ) ≤ L.U := by
    have h1 : ∑ q, (Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) q = 1 := by simp
    rw [← NNReal.coe_sum, h1, NNReal.coe_one]
    exact_mod_cast (by have := hL.aux_sym_9825.1; omega : 1 ≤ L.U)
  obtain ⟨y', hy', hr'⟩ := hf L hL Z Z id _ _ _ y 1 1 _ _ _ one_pos aux_sym_10730 hD hrep aux_sym_9871
    (fun α => aux_sym_5944.1 α) off ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
    (by simpa using hL.aux_sym_10912.2.2.2.2.1) hsum
  refine ⟨y', hy', of_nnreal_lem_241 _ hr' ?_ le_rfl ?_⟩
  · simp only [Nat.cast_one, one_mul]
    linarith
  · simp only [Nat.cast_one, one_mul]
    linarith [aux_le_lem_9047 hL]

end AuxNs5493

theorem aux_lem_31584 : auxDef_7622 := by
  intro _ hp hm hb hf A n L hL
  exact ⟨fun z hz hB j => AuxNs5493.aux_lem_485 hf hb hL z hz hB j, fun z w =>
    ⟨AuxNs5493.aux_sym_256 hp L z w, fun _ _ _ h =>
      ⟨fun _ _ hD hc => AuxNs5493.mono hL h hD hc, fun f hf ha => AuxNs5493.aux_sym_6674 hp h f hf ha,
        fun f z' w' hf hz hw => AuxNs5493.aux_decl_459 hm h f z' w' hf hz hw⟩⟩⟩

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
