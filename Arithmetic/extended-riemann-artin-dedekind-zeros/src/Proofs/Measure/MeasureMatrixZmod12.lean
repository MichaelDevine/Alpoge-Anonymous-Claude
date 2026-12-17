module

public import Proofs.Measure.MeasureZmodPrime143
public import Proofs.Measure.MeasureZmodPrimeEq53
public import Proofs.Metric.ZmodPrimeDistLe17
public import Proofs.Matrix.MatrixAlgHomZmod4
public import Proofs.Measure.MeasureMatrixZmodLe7
public import Proofs.ZMod.ZmodLogFinsetLe2
public import Proofs.General.AuxLeLemmas197
public import Proofs.Finset.LogFinsetCardNonempty

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.MeasureMatrixNs2

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.ZmodPrimeNs6 aux_sym_10207.AuxNs124.AuxNs4 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124 aux_sym_10207.AuxNs124.AuxNs1530

open Classical in
def zmodFinsetDef_16 (P : Nat.Primes) {k : ℕ} (ν : Fin k → ℤ) : Finset (OnePoint (ZMod (P : ℕ))) :=
  Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))

open aux_sym_9833.Cone in
open Classical in
theorem finset_card_le_of_zmod_lem (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ]
    [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ) (st : σ → ℕ → ℝ → ℝ≥0)
    (hst : ∀ α, AuxNs5949 sc.n (st α)) (hle : ∀ α j μ, st α j μ ≤ 1) (aux_sym_7039 : nnrealDef_121 e st)
    (lo hi : ℝ) (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi)
    (hs1 : ∀ α j μ, st α j μ ≠ 0 → 1 < μ) (hhi : hi ≤ 19 / 10 * lo) (hlh : lo ≤ hi)
    (σ' : ℝ≥0) (hσ1 : 1 ≤ σ') (h_step_41347 : (σ' : ℝ) ≤ lo)
    (P : Nat.Primes) (h_step_7542 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime]
    (E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n)) (hE : AuxNs2909 fun o α => E α o)
    {k : ℕ} (hk : 3 ≤ k) (ν : Fin k → ℤ) (hinj : Function.Injective fun v => (ν v : ZMod P))
    (s : ℤ) (h_step_6090 : ∀ v, (ν v : ZMod P) ≠ (s : ZMod P))
    (x : Fin k → w.A.M.F) (aux_sym_6817 y : w.A.M.F) {δ₁ η aux_sym_924 : ℝ} (hδ₁ : 0 ≤ δ₁)
    (hx : ∀ v : Fin k, ∃ aux_sym_538 : (w.core P).W'.M.F, AuxNs3134 aux_sym_538 ∧
      dist (w.A.auxDef_6224 P (x v)) ((w.core P).aux_decl_62 (aux_sym_4518 Finset.univ (Sum.elim
        (fun π => zmodNnrealDef_14 (w.sys P h_step_7542) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
          ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => zmodPrimeNnrealDef_6 (w.sys P h_step_7542) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ aux_sym_538)) ≤ δ₁)
    (hxi : ∃ aux_sym_1143 : (w.core P).W'.M.F, AuxNs3134 aux_sym_1143 ∧
      dist (w.A.auxDef_6224 P aux_sym_6817) ((w.core P).aux_decl_62 (aux_sym_4518 Finset.univ (Sum.elim
        (fun π => zmodPrimeNnrealDef_6 (w.sys P h_step_7542) sc.n (auxDef_5939 sc.n fun _ => 1) (E (e.lo π)))
        (fun i => zmodPrimeNnrealDef_6 (w.sys P h_step_7542) sc.n (auxDef_5939 sc.n fun _ => 1) (E (e (Sum.inr i))))) ⊞₂ aux_sym_1143)) ≤ δ₁)
    (hy : dist (w.A.auxDef_6224 P y) ((w.core P).aux_decl_62 (aux_sym_4518 Finset.univ (Sum.elim
        (fun π => zmodNnrealDef_14 (w.sys P h_step_7542) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
          (((s : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => zmodPrimeNnrealDef_6 (w.sys P h_step_7542) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))))) ≤ δ₁)
    (D : aux_sym_10033.AuxStruct29 w.A.M (k + 1)) (h_step_2853 : ∀ u, aux_sym_2804 (D.z u) ≤ aux_sym_924)
    (hDz : ∀ u : Fin k, dist (D.z u.castSucc) (σ' • x u) ≤ η)
    (h_step_44711 : dist (D.z (Fin.last k)) (hi.toNNReal • aux_sym_6817) ≤ η)
    (hp : 16 * (sc.n : ℝ) ^ 2 * (k + 2) * hi ≤ (P : ℕ))
    (h_step_50881 : 8 * √(sc.n : ℝ) * ((k + 1) * (aux_sym_924 + η + ((σ' : ℝ) + hi) * δ₁)) ≤ (P : ℕ))
    (z : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F) (hz : ∀ v, z (auxDef_5004 P ν v) = w.A.auxDef_6224 P (D.z v.castSucc))
    (hzi : z OnePoint.infty = w.A.auxDef_6224 P (D.z (Fin.last k))) :
    k * σ' * nnrealSumDef_5 sc.n st + hi * nnrealSumDef_20 e sc.n st - 2 * Fintype.card Pl -
        ((k + 1) * (η + ((σ' : ℝ) + hi) * δ₁) * aux_sym_2804 y + δ₁ * ((k + 1) * (aux_sym_924 + η + ((σ' : ℝ) + hi) * δ₁))) ≤
      aux_sym_6129 (aux_sym_10283 (P : ℕ) (insert OnePoint.infty (Finset.univ.image (auxDef_5004 P ν))) z
        ((s : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) (w.A.auxDef_6224 P y) := by
  have h_step_14561 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have h_step_5248 : (0 : ℝ) ≤ hi := by linarith
  have h_step_44547 : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ h_step_5248
  have hι : Function.Injective fun u : Fin k => (((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) :=
    fun a b h => hinj (OnePoint.coe_injective h)
  have hNcard : (zmodFinsetDef_16 P ν).card = k := by
    rw [zmodFinsetDef_16, Finset.card_image_of_injective _ hι, Finset.card_univ, Fintype.card_fin]
  have h_step_45899 : OnePoint.infty ∉ zmodFinsetDef_16 P ν := by
    intro h
    rw [zmodFinsetDef_16, Finset.mem_image] at h
    obtain ⟨v, -, aux_sym_6589⟩ := h
    exact OnePoint.coe_ne_infty _ aux_sym_6589
  choose aux_sym_538 h_step_8547 using hx
  obtain ⟨aux_sym_1143, aux_sym_5070⟩ := hxi
  obtain ⟨B, hB⟩ : ∃ B : Fin k → (w.core P).W'.M.F, ∀ u, B u = aux_sym_4518 Finset.univ (Sum.elim
      (fun π => zmodNnrealDef_14 (w.sys P h_step_7542) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
        ((((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
      (fun i => zmodPrimeNnrealDef_6 (w.sys P h_step_7542) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) := ⟨_, fun u => rfl⟩
  obtain ⟨aux_sym_10649, hBi⟩ : ∃ aux_sym_10649 : (w.core P).W'.M.F, aux_sym_10649 = aux_sym_4518 Finset.univ (Sum.elim
      (fun π => zmodPrimeNnrealDef_6 (w.sys P h_step_7542) sc.n (auxDef_5939 sc.n fun _ => 1) (E (e.lo π)))
      (fun i => zmodPrimeNnrealDef_6 (w.sys P h_step_7542) sc.n (auxDef_5939 sc.n fun _ => 1) (E (e (Sum.inr i))))) := ⟨_, rfl⟩
  have h_step_16105 : ∀ u, AuxNs3134 (aux_sym_538 u) ∧ dist (w.A.auxDef_6224 P (x u)) ((w.core P).aux_decl_62 (B u ⊞₂ aux_sym_538 u)) ≤ δ₁ := fun u => by
    rw [hB u]
    exact h_step_8547 u
  have h_step_47717 : AuxNs3134 aux_sym_1143 ∧ dist (w.A.auxDef_6224 P aux_sym_6817) ((w.core P).aux_decl_62 (aux_sym_10649 ⊞₂ aux_sym_1143)) ≤ δ₁ := by
    rw [hBi]
    exact aux_sym_5070
  obtain ⟨zc, aux_sym_1439, h_step_54034⟩ : ∃ zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F,
      (∀ u, zc ((((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) = σ' • (B u ⊞₂ aux_sym_538 u)) ∧
        zc OnePoint.infty = hi.toNNReal • (aux_sym_10649 ⊞₂ aux_sym_1143) := by
    refine ⟨fun v => if v = OnePoint.infty then hi.toNNReal • (aux_sym_10649 ⊞₂ aux_sym_1143) else
      Function.extend (fun u : Fin k => (((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        (fun u => σ' • (B u ⊞₂ aux_sym_538 u)) (fun _ => 0) v, fun u => ?_, ?_⟩
    · simp only [if_neg (OnePoint.coe_ne_infty _)]
      exact hι.extend_apply _ _ u
    · exact if_pos rfl
  have h_step_46842 : ∀ v ∈ zmodFinsetDef_16 P ν, ∃ h_step_23204 : (w.core P).W'.M.F, AuxNs3134 h_step_23204 ∧
      zc v = σ' • (aux_sym_4518 Finset.univ (Sum.elim
        (fun π => zmodNnrealDef_14 (w.sys P h_step_7542) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) v)
        (fun i => zmodPrimeNnrealDef_6 (w.sys P h_step_7542) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ h_step_23204) := by
    intro v aux_sym_6589
    rw [zmodFinsetDef_16, Finset.mem_image] at aux_sym_6589
    obtain ⟨u, -, rfl⟩ := aux_sym_6589
    exact ⟨aux_sym_538 u, (h_step_8547 u).1, by rw [aux_sym_1439 u, hB u]⟩
  have hzI : ∃ ei' : (w.core P).W'.M.F, AuxNs3134 ei' ∧
      zc OnePoint.infty = hi.toNNReal • (aux_sym_4518 Finset.univ (Sum.elim
        (fun π => zmodPrimeNnrealDef_6 (w.sys P h_step_7542) sc.n (auxDef_5939 sc.n fun _ => 1) (E (e.lo π)))
        (fun i => zmodPrimeNnrealDef_6 (w.sys P h_step_7542) sc.n (auxDef_5939 sc.n fun _ => 1) (E (e (Sum.inr i))))) ⊞₂ ei') :=
    ⟨aux_sym_1143, aux_sym_5070.1, by rw [h_step_54034, hBi]⟩
  have hs' : (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ∉ insert OnePoint.infty (zmodFinsetDef_16 P ν) := by
    rw [Finset.mem_insert, not_or]
    refine ⟨OnePoint.coe_ne_infty _, ?_⟩
    rw [zmodFinsetDef_16, Finset.mem_image]
    rintro ⟨v, -, aux_sym_6589⟩
    exact h_step_6090 v (OnePoint.coe_injective aux_sym_6589)
  have h_step_14260 : ∀ (a : w.A.M.F) (b : (w.core P).W'.M.F), dist (w.A.auxDef_6224 P a) ((w.core P).aux_decl_62 b) ≤ δ₁ →
      aux_sym_2804 b ≤ aux_sym_2804 a + δ₁ := by
    intro a b hab
    rw [← (Core.aux_eq_lem_14581 (w.core P) b b).2, ← aux_sym_4249.aux_sym_279.aux_eq_lem_7953 P a]
    have h2 := dist_triangle ((w.core P).aux_decl_62 b) (w.A.auxDef_6224 P a) 0
    rw [dist_comm ((w.core P).aux_decl_62 b) (w.A.auxDef_6224 P a)] at h2
    show dist ((w.core P).aux_decl_62 b) 0 ≤ dist (w.A.auxDef_6224 P a) 0 + δ₁
    linarith
  have h_step_25156 : ∀ (a b : w.A.M.F), aux_sym_2804 a ≤ aux_sym_2804 b + dist b a := by
    intro a b
    show dist a 0 ≤ dist b 0 + dist b a
    linarith [dist_triangle a b 0, dist_comm a b]
  have h_step_48148 : ∀ v ∈ insert OnePoint.infty (zmodFinsetDef_16 P ν), aux_sym_2804 (zc v) ≤ aux_sym_924 + η + ((σ' : ℝ) + hi) * δ₁ := by
    intro v aux_sym_6589
    rw [Finset.mem_insert] at aux_sym_6589
    rcases aux_sym_6589 with rfl | aux_sym_6589
    · rw [h_step_54034, aux_sym_10020.aux_eq_lem_14871, h_step_44547]
      have h1 := h_step_14260 aux_sym_6817 _ h_step_47717.2
      have h3 := h_step_25156 (hi.toNNReal • aux_sym_6817) (D.z (Fin.last k))
      rw [aux_sym_10020.aux_eq_lem_14871, h_step_44547] at h3
      have h4 := h_step_2853 (Fin.last k)
      have h5 : hi * aux_sym_2804 (aux_sym_10649 ⊞₂ aux_sym_1143) ≤ hi * aux_sym_2804 aux_sym_6817 + hi * δ₁ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left h1 h_step_5248
      have aux_sym_10106 : 0 ≤ (σ' : ℝ) * δ₁ := by positivity
      have h7 : ((σ' : ℝ) + hi) * δ₁ = σ' * δ₁ + hi * δ₁ := by ring
      linarith [h_step_44711]
    · rw [zmodFinsetDef_16, Finset.mem_image] at aux_sym_6589
      obtain ⟨u, -, rfl⟩ := aux_sym_6589
      rw [aux_sym_1439 u, aux_sym_10020.aux_eq_lem_14871]
      have h1 := h_step_14260 (x u) _ (h_step_16105 u).2
      have h3 := h_step_25156 (σ' • x u) (D.z u.castSucc)
      rw [aux_sym_10020.aux_eq_lem_14871] at h3
      have h4 := h_step_2853 u.castSucc
      have h5 : (σ' : ℝ) * aux_sym_2804 (B u ⊞₂ aux_sym_538 u) ≤ σ' * aux_sym_2804 (x u) + σ' * δ₁ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg σ')
      have aux_sym_10106 : 0 ≤ hi * δ₁ := by positivity
      have h7 : ((σ' : ℝ) + hi) * δ₁ = σ' * δ₁ + hi * δ₁ := by ring
      linarith [hDz u]
  have hwit := aux_sym_10207.AuxNs124.MeasureZmodNs81.le_of_zmod_lem_52 w sc e st hst hle aux_sym_7039 lo hi hsupp hs1 hhi hlh σ' hσ1 h_step_41347 P h_step_7542
    E hE (zmodFinsetDef_16 P ν) h_step_45899 (by rw [hNcard]; exact hk) zc h_step_46842 hzI _ hs' h_step_48148 (by rw [hNcard]; exact hp)
    (by rw [hNcard]; exact h_step_50881)
  rw [hNcard] at hwit
  have h_step_42960 : ∀ v, dist (z (auxDef_5004 P ν v))
      ((w.core P).aux_decl_62 (zc ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))) ≤
      η + ((σ' : ℝ) + hi) * δ₁ := by
    intro v
    rw [hz v, aux_sym_1439 v, Core.eq_of_nnreal_lem_250]
    have h1 := dist_triangle (w.A.auxDef_6224 P (D.z v.castSucc)) (w.A.auxDef_6224 P (σ' • x v))
      (σ' • (w.core P).aux_decl_62 (B v ⊞₂ aux_sym_538 v))
    rw [aux_sym_4249.aux_sym_279.eq_of_nnreal_lem_449, aux_sym_10020.dist_eq_of_nnreal_lem] at h1
    have h2 := w.dist_le_lem_162 P (D.z v.castSucc) (σ' • x v)
    rw [aux_sym_4249.aux_sym_279.eq_of_nnreal_lem_449] at h2
    have h3 := mul_le_mul_of_nonneg_left (h_step_16105 v).2 (NNReal.coe_nonneg σ')
    have h4 : 0 ≤ hi * δ₁ := by positivity
    have h7 : ((σ' : ℝ) + hi) * δ₁ = σ' * δ₁ + hi * δ₁ := by ring
    linarith [hDz v]
  have h_step_340 : dist (z OnePoint.infty) ((w.core P).aux_decl_62 (zc OnePoint.infty)) ≤ η + ((σ' : ℝ) + hi) * δ₁ := by
    rw [hzi, h_step_54034, Core.eq_of_nnreal_lem_250]
    have h1 := dist_triangle (w.A.auxDef_6224 P (D.z (Fin.last k))) (w.A.auxDef_6224 P (hi.toNNReal • aux_sym_6817))
      (hi.toNNReal • (w.core P).aux_decl_62 (aux_sym_10649 ⊞₂ aux_sym_1143))
    rw [aux_sym_4249.aux_sym_279.eq_of_nnreal_lem_449, aux_sym_10020.dist_eq_of_nnreal_lem, h_step_44547] at h1
    have h2 := w.dist_le_lem_162 P (D.z (Fin.last k)) (hi.toNNReal • aux_sym_6817)
    rw [aux_sym_4249.aux_sym_279.eq_of_nnreal_lem_449] at h2
    have h3 := mul_le_mul_of_nonneg_left h_step_47717.2 h_step_5248
    have h4 : 0 ≤ (σ' : ℝ) * δ₁ := by positivity
    have h7 : ((σ' : ℝ) + hi) * δ₁ = σ' * δ₁ + hi * δ₁ := by ring
    linarith [h_step_44711]
  have hfin := aux_sym_10207.AuxNs124.AuxNs2469.zmod_finset_le_of_prime_lem_2 w P ν s zc _ hwit z h_step_42960 h_step_340 (w.A.auxDef_6224 P y) hy
  rw [aux_sym_4249.aux_sym_279.aux_eq_lem_7953] at hfin
  have hsum : ∑ v ∈ insert OnePoint.infty (zmodFinsetDef_16 P ν), aux_sym_2804 (zc v) ≤
      (k + 1) * (aux_sym_924 + η + ((σ' : ℝ) + hi) * δ₁) := by
    calc ∑ v ∈ insert OnePoint.infty (zmodFinsetDef_16 P ν), aux_sym_2804 (zc v)
        ≤ ∑ _v ∈ insert OnePoint.infty (zmodFinsetDef_16 P ν), (aux_sym_924 + η + ((σ' : ℝ) + hi) * δ₁) :=
          Finset.sum_le_sum h_step_48148
      _ = (k + 1) * (aux_sym_924 + η + ((σ' : ℝ) + hi) * δ₁) := by
          rw [Finset.sum_const, Finset.card_insert_eq_ite, if_neg h_step_45899, hNcard, nsmul_eq_mul]
          push_cast
          ring
  have hm := mul_le_mul_of_nonneg_left hsum hδ₁
  unfold zmodFinsetDef_16 at hm
  linarith

open Classical in
theorem zmod_dist_ne_zero_lem (hS : expNnrealDef_4) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) → (∀ u, (|ν u| : ℝ) ≤ H) →
    ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (B' : aux_sym_1797 → Box Q) (Z : aux_sym_1797 → Box N), AuxNs2909 (aux_sym_352 B' Z) → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : aux_sym_10033.AuxStruct29 w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = aux_sym_3825 (ν u)) →
      D.g (Fin.last k) = aux_sym_10033.aux_sym_439 OnePoint.infty →
    ∀ η aux_sym_924 : ℝ, 0 ≤ η → η ≤ 5 * ((σ' : ℝ) + hi) → aux_sym_924 ≤ 10 * ((σ' : ℝ) + hi) * sc.T → (∀ u, aux_sym_2804 (D.z u) ≤ aux_sym_924) →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (zmodDef_263 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y (aux_sym_352 B' Z)) ≤ η) →
      dist (D.z (Fin.last k)) (hi.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e Z) ⊞₂ hi.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e B')) ≤ η →
    sc.ω.AuxNs6603 (2 * (sc.T ^ c₁)⁻¹) fun P => Function.Injective (fun v => (ν v : ZMod P)) ∧
      (∀ v, (ν v : ZMod P) ≠ (s : ZMod P)) ∧
      ∀ z : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F, (∀ v, z (auxDef_5004 P ν v) = w.A.auxDef_6224 P (D.z v.castSucc)) →
        z OnePoint.infty = w.A.auxDef_6224 P (D.z (Fin.last k)) →
        k * σ' * nnrealSumDef_5 sc.n st + hi * nnrealSumDef_20 e sc.n st - 2 * Fintype.card Pl -
            ((k + 1) * (η + ((σ' : ℝ) + hi) * (sc.T ^ c₁)⁻¹) * aux_sym_2804 ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s).Y (fun o => zmodDef_292 (B' o) (Z o))) +
              (sc.T ^ c₁)⁻¹ * ((k + 1) * (aux_sym_924 + η + ((σ' : ℝ) + hi) * (sc.T ^ c₁)⁻¹))) ≤
          aux_sym_6129 (aux_sym_10283 (P : ℕ) (insert OnePoint.infty (Finset.univ.image (auxDef_5004 P ν))) z
            ((s : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) (w.A.auxDef_6224 P ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s).Y (fun o => zmodDef_292 (B' o) (Z o)))) := by
  obtain ⟨aux_sym_9065, hL⟩ := aux_sym_10207.AuxNs124.MeasureZmodNs88.zmod_prime_le_lem_6 hS c₁
  refine ⟨aux_sym_9065 + c₁ + 8, ?_⟩
  intro c hc w sc g h_step_5876 hG Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ H h_step_10179 lo hi hsupp hhi hlh J k ν h_step_30667 hk h_step_33949
    h_step_11153 σ' hσ1 h_step_41347 h_step_16452 hΛ B' Z h_step_10233 s h_step_53213 h_step_6090 D h_step_5815 h_step_15703 η aux_sym_924 h_step_25833 h_step_45508 h_step_28932 h_step_2853 hDz h_step_44711
  have hT := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_41943 := sc.aux_sym_10381
  have h_step_14561 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have h_step_11548 : (1 : ℝ) ≤ lo := h_step_14561.trans h_step_41347
  have h_step_5248 : (0 : ℝ) ≤ hi := by linarith
  have h_step_24761 : ∀ x : ℝ, x ≤ sc.T ^ ((1 : ℝ) / 100) → x ≤ sc.T := fun x hx => by
    have := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (show (1 : ℝ) / 100 ≤ 1 by norm_num)
    rw [Real.rpow_one] at this
    linarith
  have h_step_42454 : (k : ℝ) ≤ sc.T := h_step_24761 _ h_step_33949
  have hUX : AuxNs2909 fun o => zmodDef_292 (B' o) (Z o) := AuxNs2909.comp h_step_10233 aux_lem_29417
  have h_step_16642 : sc.T ≤ (σ' : ℝ) * sc.G * sc.T := by
    have h1 : (1 : ℝ) ≤ (σ' : ℝ) * sc.G := by nlinarith
    nlinarith
  have h_step_34305 : sc.T ^ (c₁ + 2) ≤ sc.ω.Λ := by
    refine le_trans ?_ hΛ
    calc sc.T ^ (c₁ + 2) ≤ sc.T ^ c := pow_le_pow_right₀ aux_sym_9572 (by omega)
      _ ≤ ((σ' : ℝ) * sc.G * sc.T) ^ c := pow_le_pow_left₀ (by linarith) h_step_16642 c
  have h_step_54407 := aux_sym_10207.AuxNs124.ZmodLogNs2.zmod_ne_of_log_lem sc.ω c₁ ν h_step_30667 s h_step_6090 hT h_step_33949 h_step_10179.aux_sym_6723 h_step_10179.log_fld_53
    h_step_11153 h_step_53213 h_step_34305
  have h_step_20368 := hL c (by omega) w sc g h_step_5876 hG e st m l L q₀ N Q H h_step_10179 J ν h_step_33949 h_step_11153 s h_step_53213 B' Z h_step_10233
  refine AuxNs26.AuxNs6603.mono sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω h_step_20368 h_step_54407) (two_mul _).symm.le ?_
  rintro P h_step_32314 ⟨hl, hinj, aux_sym_4289⟩
  refine ⟨hinj, aux_sym_4289, fun z hz hzi => ?_⟩
  haveI : Fact (P : ℕ).Prime := ⟨P.prop⟩
  obtain ⟨-, -, h_step_54648, h_step_15947, -, -, -, h_step_33477⟩ := id h_step_5876.2
  have h_step_10953 : 1 ≤ g.β := (one_le_pow₀ aux_sym_9572).trans h_step_54648
  have h_step_45884 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  have h_step_5868 := sc.aux_sym_7862 P h_step_32314
  have h_step_13296 : (100 : ℝ) ≤ sc.lo := by
    have h1 : sc.T ≤ g.β * sc.T := by nlinarith
    have h2 : g.β * sc.T ≤ (g.β * sc.T) ^ c := le_self_pow₀ h_step_45884 (by omega)
    linarith
  have h_step_7542 : 7 ≤ (P : ℕ) := by
    have : (7 : ℝ) ≤ (P : ℕ) := by linarith [h_step_5868.1]
    exact_mod_cast this
  have h_step_33655 : 0 ≤ sc.Y := by linarith [h_step_5868.2]
  have hδ₁ : (sc.T ^ c₁)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_9572)
  have h_step_10635 : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
  obtain ⟨hp, h_step_50881⟩ := aux_sym_10207.AuxNs124.AuxNs4038.aux_le_lem_4521 (c := c) (n := sc.n) (k := k) (p := ((P : ℕ) : ℝ)) (by omega) hT h_step_41943
    h_step_14561 sc.aux_le_lem_10431 h_step_42454 h_step_5248 h_step_16452 h_step_28932 h_step_45508 hδ₁ hΛ sc.aux_le_lem_5138 h_step_33655 (h_step_33477.trans (mul_le_mul_of_nonneg_left h_step_5868.1 (by norm_num)))
  have hq : ∀ α, (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / Q α) ≤ sc.τ / 4 := by
    intro α
    have hQ := h_step_10179.fld_981 α
    have aux_sym_514 : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ h_step_45884 (by omega)
    have h_step_29079 : 0 ≤ sc.Y ^ sc.n := pow_nonneg h_step_33655 _
    have h_step_18664 : (0 : ℝ) < Q α := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    have hcard : (Fintype.card σ : ℝ) ≤ sc.T := h_step_24761 _ h_step_10179.card_le
    have hτ : g.β⁻¹ ≤ sc.τ := h_step_5876.1.2
    have h_step_45916 : (0 : ℝ) < g.β := by linarith
    have h1 : 10 * sc.Y ^ sc.n / Q α ≤ 10 / (g.β * sc.T) ^ 2 := by
      rw [div_le_div_iff₀ h_step_18664 (by positivity)]
      have : sc.Y ^ sc.n * (g.β * sc.T) ^ 2 ≤ Q α :=
        le_trans (mul_le_mul_of_nonneg_left aux_sym_514 h_step_29079) hQ
      linarith
    have h2 : sc.T * (10 / (g.β * sc.T) ^ 2) ≤ g.β⁻¹ / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num), inv_mul_eq_div, le_div_iff₀ h_step_45916]
      have h_step_31637 : 40 ≤ g.β * sc.T := by
        have : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) h_step_10953
        linarith
      have key : sc.T * 10 * 4 * g.β ≤ (g.β * sc.T) ^ 2 := by
        calc sc.T * 10 * 4 * g.β = 40 * (g.β * sc.T) := by ring
          _ ≤ (g.β * sc.T) * (g.β * sc.T) := mul_le_mul_of_nonneg_right h_step_31637 (by positivity)
          _ = (g.β * sc.T) ^ 2 := by ring
      linarith [key]
    calc (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / Q α) ≤ sc.T * (10 / (g.β * sc.T) ^ 2) :=
          mul_le_mul hcard h1 (by positivity) (by linarith)
      _ ≤ g.β⁻¹ / 4 := h2
      _ ≤ sc.τ / 4 := by linarith
  have h_step_26865 : ∀ α, aux_sym_297 (fun ω => aux_sym_1850 (fun o => zmodDef_292 (B' o) (Z o) α) ω ≠
      ∑ β, (1 : Matrix σ σ ℤ) α β * aux_sym_1850 (fun o => zmodDef_292 (B' o) (Z o) β) ω) ≤ sc.τ / 4 := by
    intro α
    have h0 : aux_sym_297 (fun ω => aux_sym_1850 (fun o => zmodDef_292 (B' o) (Z o) α) ω ≠
        ∑ β, (1 : Matrix σ σ ℤ) α β * aux_sym_1850 (fun o => zmodDef_292 (B' o) (Z o) β) ω) = 0 := by
      first
        | exact aux_sym_4249.aux_sym_1256.AuxNs325.aux_eq_zero_lem_490 (fun ω h => h (by simp [Matrix.one_apply]))
        | simp [Matrix.one_apply, pr]
    rw [h0]
    exact div_nonneg sc.aux_sym_3445.le (by norm_num)
  obtain ⟨E, h_step_50981, aux_sym_4735, -⟩ := aux_sym_10207.AuxNs204.AuxNs4919.zmod_le_of_matrix_card_lem (1 : Matrix σ σ ℤ) h_step_32314
    (X := fun α o => zmodDef_292 (B' o) (Z o) α) (X' := fun α o => zmodDef_292 (B' o) (Z o) α) hUX h_step_26865 hq
  have h_step_36301 : AuxNs1163 sc.τ E (fun α => aux_sym_1850 fun o => zmodDef_292 (B' o) (Z o) α) :=
    ⟨h_step_50981, fun α => (aux_sym_4735 α).trans (by linarith [sc.aux_sym_3445])⟩
  obtain ⟨hxl, h_step_23267, aux_sym_4173⟩ := hl h_step_7542 E h_step_36301
  have h_step_27603 : dist (D.z (Fin.last k)) (hi.toNNReal • (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e Z) ⊞₂
      aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e B'))) ≤ η := by
    rw [aux_sym_10020.aux_sym_7451]
    exact h_step_44711
  exact finset_card_le_of_zmod_lem w sc e st (fun α => (J α).aux_sym_3831) h_step_10179.le_one h_step_10179.aux_sym_3472 lo hi hsupp
    (fun α j μ h => ((J α).supp j μ h).1) hhi hlh σ' hσ1 h_step_41347 P h_step_7542 E h_step_50981 hk ν hinj s aux_sym_4289
    (fun u => (zmodDef_263 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y (aux_sym_352 B' Z))
    (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e Z) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e B'))
    ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s).Y (fun o => zmodDef_292 (B' o) (Z o))) h_step_10635 hxl h_step_23267 aux_sym_4173 D h_step_2853 hDz
    h_step_27603 hp h_step_50881 z hz hzi

end aux_sym_10207.AuxNs124.MeasureMatrixNs2
