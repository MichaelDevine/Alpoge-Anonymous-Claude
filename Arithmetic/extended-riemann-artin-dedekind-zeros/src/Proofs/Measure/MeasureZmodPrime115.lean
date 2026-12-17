module

public import Proofs.Measure.MeasurableMeasureIntegrable75
public import Proofs.Metric.ZmodPrimeDistLe12
public import Proofs.Measure.MeasureZmodPrime102
public import Proofs.Measure.MeasurableMeasureIntegral104
public import Proofs.Metric.ZmodPrimeDistEqZero
public import Proofs.Measure.MeasureFilterDistLe15
public import Proofs.Measure.MeasureZmodPrimeEq51

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.MeasureZmodNs78

open aux_sym_9833 aux_sym_9833.Cone aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_10207.AuxNs124 aux_sym_10207.aux_sym_5838 aux_sym_9833.ZmodPrimeNs6

variable {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ]

def aux_decl_114 {k : ℕ} (ν : Fin k → ℤ) (v₀ : ℤ) : Fin (k + 1) → ℤ := Fin.snoc (α := fun _ => ℤ) ν v₀

@[simp] theorem aux_eq_lem_9171 {k : ℕ} (ν : Fin k → ℤ) (v₀ : ℤ) (u : Fin k) : aux_decl_114 ν v₀ u.castSucc = ν u := by
  simp [aux_decl_114]

@[simp] theorem aux_eq_lem_1384 {k : ℕ} (ν : Fin k → ℤ) (v₀ : ℤ) : aux_decl_114 ν v₀ (Fin.last k) = v₀ := by
  simp [aux_decl_114]

open Classical in
theorem zmod_finset_le_of_prime_lem_4 (w : aux_sym_9833.AuxNs1686) (P : Nat.Primes) [Fact (P : ℕ).Prime] {k : ℕ} (ν : Fin k → ℤ) (s : ℤ)
    (zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F) (aux_sym_3429 : (w.core P).W'.M.F) {b : ℝ}
    (hwit : b ≤ aux_sym_6129 (aux_sym_312 (P : ℕ)
        (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) zc
        (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) aux_sym_3429)
    (z : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F) (d : Fin k → ℝ) {δ' : ℝ}
    (hz : ∀ v, dist (z (auxDef_5004 P ν v)) ((w.core P).aux_decl_62 (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) ≤ d v)
    (y : (w.A.res P).M.F) (hy : dist y ((w.core P).aux_decl_62 aux_sym_3429) ≤ δ') :
    b - ((∑ v, d v) * aux_sym_2804 y + δ' * ∑ v ∈ (Finset.univ.image fun v =>
        (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))), aux_sym_2804 (zc v)) ≤
      aux_sym_6129 (aux_sym_10283 (P : ℕ) (Finset.univ.image (auxDef_5004 P ν)) z ((s : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) y := by
  set C : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with h_step_29206
  set aux_sym_10933 : Finset (OnePoint (aux_sym_7243 P)) := Finset.univ.image (auxDef_5004 P ν) with h_step_35146
  set r := aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ) (K := aux_sym_7243 P) with hr
  have hinj : Function.Injective r := r.injective
  have hinv : ∀ x, Function.invFun r (r x) = x := fun x => Function.leftInverse_invFun hinj x
  have h_step_52044 : ∀ v, r (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = auxDef_5004 P ν v := fun v => by
    rw [hr, zmod_eq_of_prime_lem]; rfl
  have hC : C.map r = aux_sym_10933 := by
    rw [h_step_29206, h_step_35146, Finset.map_eq_image, Finset.image_image]
    congr 1
  set z' : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F := fun t => (w.core P).aux_decl_62 (zc (Function.invFun r t)) with hz'
  have hs : r (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = ((s : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) := by
    rw [hr, zmod_eq_of_prime_lem]
  have e1 : aux_sym_6129 (aux_sym_312 (P : ℕ) C zc (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) aux_sym_3429 =
      aux_sym_6129 (aux_sym_10283 (P : ℕ) aux_sym_10933 z' ((s : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) ((w.core P).aux_decl_62 aux_sym_3429) := by
    rw [aux_sym_10207.AuxNs124.AuxNs4.eq_of_zmod_prime_lem_8 w P C zc _ aux_sym_3429, hC, hs]
  have aux_sym_6898 : 0 ≤ δ' := dist_nonneg.trans hy
  have aux_sym_10268 : ∀ v, dist (z (auxDef_5004 P ν v)) (z' (auxDef_5004 P ν v)) ≤ d v := by
    intro v
    have : z' (auxDef_5004 P ν v) = (w.core P).aux_decl_62 (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) := by
      rw [← h_step_52044 v]
      exact congrArg (fun x => (w.core P).aux_decl_62 (zc x)) (hinv _)
    rw [this]; exact hz v
  have hlip : dist (aux_sym_10283 (P : ℕ) aux_sym_10933 z ((s : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)))
      (aux_sym_10283 (P : ℕ) aux_sym_10933 z' ((s : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) ≤ ∑ v, d v := by
    refine (dist_sum_le_lem_6 _ _ _ _ _).trans ?_
    rw [h_step_35146]
    refine (Finset.sum_image_le_of_nonneg fun t _ => dist_nonneg).trans ?_
    exact Finset.sum_le_sum fun v _ => aux_sym_10268 v
  have hn' : aux_sym_2804 (aux_sym_10283 (P : ℕ) aux_sym_10933 z' ((s : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) ≤ ∑ v ∈ C, aux_sym_2804 (zc v) := by
    refine (sum_le_lem_265 _ _ _ _).trans (le_of_eq ?_)
    rw [← hC, Finset.sum_map]
    refine Finset.sum_congr rfl fun v _ => ?_
    show aux_sym_2804 ((w.core P).aux_decl_62 (zc (Function.invFun r (r v)))) = aux_sym_2804 (zc v)
    rw [hinv]
    exact (Core.aux_eq_lem_14581 (w.core P) (zc v) (zc v)).2
  have m1 := aux_le_lem_3977 y (aux_sym_10283 (P : ℕ) aux_sym_10933 z ((s : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)))
    (aux_sym_10283 (P : ℕ) aux_sym_10933 z' ((s : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)))
  have aux_sym_1112 := aux_le_lem_3977 (aux_sym_10283 (P : ℕ) aux_sym_10933 z' ((s : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) y ((w.core P).aux_decl_62 aux_sym_3429)
  rw [aux_sym_876 y, aux_sym_876 y] at m1
  have a1 := neg_abs_le (aux_sym_6129 (aux_sym_10283 (P : ℕ) aux_sym_10933 z ((s : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) y -
    aux_sym_6129 (aux_sym_10283 (P : ℕ) aux_sym_10933 z' ((s : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) y)
  have a2 := neg_abs_le (aux_sym_6129 (aux_sym_10283 (P : ℕ) aux_sym_10933 z' ((s : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) y -
    aux_sym_6129 (aux_sym_10283 (P : ℕ) aux_sym_10933 z' ((s : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) ((w.core P).aux_decl_62 aux_sym_3429))
  have hny := aux_sym_6881 y
  have aux_sym_8407 : aux_sym_2804 y * dist (aux_sym_10283 (P : ℕ) aux_sym_10933 z ((s : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)))
      (aux_sym_10283 (P : ℕ) aux_sym_10933 z' ((s : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) ≤ aux_sym_2804 y * (∑ v, d v) :=
    mul_le_mul_of_nonneg_left hlip hny
  have aux_sym_6691 : aux_sym_2804 (aux_sym_10283 (P : ℕ) aux_sym_10933 z' ((s : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) * dist y ((w.core P).aux_decl_62 aux_sym_3429) ≤
      (∑ v ∈ C, aux_sym_2804 (zc v)) * δ' :=
    mul_le_mul hn' hy dist_nonneg ((aux_sym_6881 _).trans hn')
  rw [e1] at hwit
  nlinarith

open Classical in
theorem aux_sym_912 (w : aux_sym_9833.AuxNs1686) (e : aux_sym_6449 Pl h_step_43816 σ) (st : σ → ℕ → ℝ → ℝ≥0) (n : ℕ)
    (hst : ∀ α, AuxNs5949 n (st α)) (h_step_46747 : nnrealDef_121 e st) (hle : ∀ α j μ, st α j μ ≤ 1)
    {lo hi Lp : ℝ} (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) (hlo : 1 ≤ lo) (hlh : lo ≤ hi)
    (hhi : hi ≤ 19 / 10 * lo) (hs1 : ∀ α j μ, st α j μ ≠ 0 → 1 < μ ∧ μ < Lp)
    (P : Nat.Primes) [Fact (P : ℕ).Prime] (h_step_7542 : 7 ≤ (P : ℕ)) (hLp : Lp ≤ P)
    (E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) (hE : AuxNs2909 fun o α => E α o)
    {k : ℕ} (hk : 3 ≤ k) (ν : Fin k → ℤ) (v₀ : ℤ)
    (hinj : Function.Injective fun u : Fin (k + 1) => ((aux_decl_114 ν v₀ u : ℤ) : ZMod (P : ℕ)))
    (s : ℤ) (hs : ∀ u : Fin (k + 1), ((s : ℤ) : ZMod (P : ℕ)) ≠ ((aux_decl_114 ν v₀ u : ℤ) : ZMod (P : ℕ)))
    (σ' : ℝ≥0) (hσ1 : 1 ≤ σ') (h_step_41347 : (σ' : ℝ) ≤ lo)
    (x : Fin k → (w.A.res P).M.F) (x₀ y : (w.A.res P).M.F) {δ₁ δ₂ δ₃ δ : ℝ}
    (hx : ∀ u, ∃ aux_sym_538 : (w.core P).W'.M.F, AuxNs3134 aux_sym_538 ∧
      dist (x u) ((w.core P).aux_decl_62 (aux_sym_4518 Finset.univ (Sum.elim
        (fun π => zmodNnrealDef_14 (w.sys P h_step_7542) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
          ((((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => zmodPrimeNnrealDef_6 (w.sys P h_step_7542) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ aux_sym_538)) ≤ δ₁)
    (hx₀ : ∃ ev : (w.core P).W'.M.F, AuxNs3134 ev ∧
      dist x₀ ((w.core P).aux_decl_62 (aux_sym_4518 Finset.univ
        (fun π => zmodNnrealDef_14 (w.sys P h_step_7542) n (auxDef_5939 n fun _ => 1) 0 (E (e.up π)) (E (e.lo π))
          ((((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) ⊞₂ ev)) ≤ δ₂)
    (hy : dist y ((w.core P).aux_decl_62 (aux_sym_4518 Finset.univ (Sum.elim
        (fun π => zmodNnrealDef_14 (w.sys P h_step_7542) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
          (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        (fun i => zmodPrimeNnrealDef_6 (w.sys P h_step_7542) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))))) ≤ δ₃)
    (z : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F)
    (hz : ∀ u : Fin k, dist (z (auxDef_5004 P (aux_decl_114 ν v₀) u.castSucc)) (σ' • x u) ≤ δ)
    (hz₀ : dist (z (auxDef_5004 P (aux_decl_114 ν v₀) (Fin.last k))) (lo.toNNReal • x₀) ≤ δ)
    (hp : 16 * (n : ℝ) ^ 2 * (k + 2) * hi ≤ (P : ℕ))
    (h_step_34892 : 8 * √(n : ℝ) * (σ' * ∑ u, (aux_sym_2804 (x u) + δ₁) + lo * (aux_sym_2804 x₀ + δ₂)) ≤ (P : ℕ)) :
    k * σ' * nnrealSumDef_5 n st - nnrealSumDef_3 e n st + lo * nnrealSumDef_16 e n st - 2 * Fintype.card Pl -
        (((k + 1) * δ + k * σ' * δ₁ + lo * δ₂) * aux_sym_2804 y + δ₃ * (σ' * ∑ u, (aux_sym_2804 (x u) + δ₁) + lo * (aux_sym_2804 x₀ + δ₂))) ≤
      aux_sym_6129 (aux_sym_10283 (P : ℕ) (Finset.univ.image (auxDef_5004 P (aux_decl_114 ν v₀))) z ((s : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) y := by
  classical
  have h_step_54627 : 0 ≤ lo := by linarith
  have h_step_21306 : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ h_step_54627
  have h_step_4069 : ∀ α, AuxNs2909 (E α) := fun α =>
    hE.comp (aux_lem_30302 (Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ n)) α) fun x => ⟨fun _ => x, rfl⟩)
  have aux_sym_8036 : ∀ π, e.up π ≠ e.lo π := by
    intro π h
    have := e.injective h
    simp at this
  have h_step_19262 : ∀ π, AuxNs2909 (aux_sym_352 (E (e.up π)) (E (e.lo π))) := by
    intro π
    refine hE.comp (aux_lem_30302 ((Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ n)) (e.up π)).prod
      (Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ n)) (e.lo π))) fun x => ?_)
    refine ⟨fun α => if α = e.up π then x.1 else x.2, ?_⟩
    simp [(aux_sym_8036 π).symm]
  have hB1 : AuxNs5949 n (auxDef_5939 n fun _ => (1 : ℝ≥0)) := by
    refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
    · unfold aux_sym_9833.Cone.auxDef_5939; split_ifs <;> exact measurable_const
    · unfold aux_sym_9833.Cone.auxDef_5939; split_ifs <;> simp
    · unfold aux_sym_9833.Cone.auxDef_5939; split_ifs <;> first | exact le_rfl | (exfalso; omega) | simp
    · unfold aux_sym_9833.Cone.auxDef_5939; rw [if_neg (by omega)]
  have h_step_1054 : AuxNs5949 n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  have aux_sym_903 : ∀ (t : ℝ≥0) (v : OnePoint (ZMod (P : ℕ))),
      t • aux_sym_4518 Finset.univ (Sum.elim
        (fun π => zmodNnrealDef_14 (w.sys P h_step_7542) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) v)
        (fun i => zmodPrimeNnrealDef_6 (w.sys P h_step_7542) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) = aux_sym_4518 Finset.univ (Sum.elim
        (fun π => zmodNnrealDef_14 (w.sys P h_step_7542) n (t • st (e.up π)) (t • st (e.lo π)) (E (e.up π)) (E (e.lo π)) v)
        (fun i => zmodPrimeNnrealDef_6 (w.sys P h_step_7542) n (t • st (e (Sum.inr i))) (E (e (Sum.inr i))))) := by
    intro t v
    rw [aux_sym_4249.aux_sym_1256.aux_sym_670]
    congr 1
    funext j
    rcases j with π | i
    · exact (aux_sym_9833.Cone.AuxStruct209.eq_of_zmod_nnreal_lem_53 (w.sys P h_step_7542) (hst _) (hst _) t (h_step_19262 π) _).symm
    · exact (aux_lem_17964 (w.sys P h_step_7542) (hst _) t (h_step_4069 _)).symm
  have h_step_26231 : ∀ v : OnePoint (ZMod (P : ℕ)),
      lo.toNNReal • aux_sym_4518 Finset.univ
        (fun π => zmodNnrealDef_14 (w.sys P h_step_7542) n (auxDef_5939 n fun _ => (1 : ℝ≥0)) 0 (E (e.up π)) (E (e.lo π)) v) = aux_sym_4518 Finset.univ
        (fun π => zmodNnrealDef_14 (w.sys P h_step_7542) n (auxDef_5939 n fun _ => lo.toNNReal) 0 (E (e.up π)) (E (e.lo π)) v) := by
    intro v
    rw [aux_sym_4249.aux_sym_1256.aux_sym_670]
    congr 1
    funext π
    have h := aux_sym_9833.Cone.AuxStruct209.eq_of_zmod_nnreal_lem_53 (w.sys P h_step_7542) hB1 h_step_1054 lo.toNNReal (h_step_19262 π) v
    have h1 : lo.toNNReal • (auxDef_5939 n fun _ => (1 : ℝ≥0)) = auxDef_5939 n fun _ => lo.toNNReal := by
      funext j μ
      simp only [aux_sym_9833.Cone.auxDef_5939, Pi.smul_apply]
      split_ifs <;> simp
    rw [h1, _root_.smul_zero] at h
    exact h.symm
  choose aux_sym_538 h_step_8547 hxu using hx
  obtain ⟨ev, aux_sym_398, hxv⟩ := hx₀
  obtain ⟨g, aux_sym_8786, hgl⟩ : ∃ g : Fin (k + 1) → (w.core P).W'.M.F,
      (∀ u : Fin k, g u.castSucc = σ' • (aux_sym_4518 Finset.univ (Sum.elim
        (fun π => zmodNnrealDef_14 (w.sys P h_step_7542) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) (((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        (fun i => zmodPrimeNnrealDef_6 (w.sys P h_step_7542) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ aux_sym_538 u)) ∧
      g (Fin.last k) = lo.toNNReal • (aux_sym_4518 Finset.univ
        (fun π => zmodNnrealDef_14 (w.sys P h_step_7542) n (auxDef_5939 n fun _ => 1) 0 (E (e.up π)) (E (e.lo π)) (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ⊞₂ ev) :=
    ⟨Fin.snoc (α := fun _ => (w.core P).W'.M.F) (fun u => σ' • (aux_sym_4518 Finset.univ (Sum.elim
        (fun π => zmodNnrealDef_14 (w.sys P h_step_7542) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) (((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        (fun i => zmodPrimeNnrealDef_6 (w.sys P h_step_7542) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ aux_sym_538 u))
      (lo.toNNReal • (aux_sym_4518 Finset.univ
        (fun π => zmodNnrealDef_14 (w.sys P h_step_7542) n (auxDef_5939 n fun _ => 1) 0 (E (e.up π)) (E (e.lo π)) (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ⊞₂ ev)), fun u => by simp, by simp⟩
  obtain ⟨zc, aux_sym_1439⟩ : ∃ zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F,
      ∀ u, zc (((aux_decl_114 ν v₀ u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = g u := by
    refine ⟨fun t => if h : ∃ u, t = (((aux_decl_114 ν v₀ u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) then g h.choose else 0, fun u => ?_⟩
    have h : ∃ u', (((aux_decl_114 ν v₀ u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = (((aux_decl_114 ν v₀ u' : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) := ⟨u, rfl⟩
    have hu : h.choose = u := (hinj (OnePoint.coe_injective h.choose_spec)).symm
    simp only [dif_pos h, hu]
  have h_step_30667 : Function.Injective fun v : Fin k => ((ν v : ℤ) : ZMod (P : ℕ)) := by
    intro a b h
    have : a.castSucc = b.castSucc := hinj (by simpa using h)
    exact Fin.castSucc_injective _ this
  have hv₀ : ∀ u, ((v₀ : ℤ) : ZMod (P : ℕ)) ≠ ((ν u : ℤ) : ZMod (P : ℕ)) := by
    intro u h
    have := hinj (a₁ := Fin.last k) (a₂ := u.castSucc) (by simpa using h)
    exact (Fin.castSucc_lt_last u).ne' this
  have aux_sym_4750 : ((s : ℤ) : ZMod (P : ℕ)) ≠ ((v₀ : ℤ) : ZMod (P : ℕ)) := by simpa using hs (Fin.last k)
  have h_step_6090 : ∀ u, ((s : ℤ) : ZMod (P : ℕ)) ≠ ((ν u : ℤ) : ZMod (P : ℕ)) := fun u => by simpa using hs u.castSucc
  have hC : (Finset.univ.image fun u : Fin (k + 1) => (((aux_decl_114 ν v₀ u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) =
      insert (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) := by
    ext t
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Fin.exists_fin_succ',
      aux_eq_lem_9171, aux_eq_lem_1384, @eq_comm _ t]
    tauto
  have h_step_18691 : ∀ u : Fin k, ∃ h_step_23204 : (w.core P).W'.M.F, AuxNs3134 h_step_23204 ∧
      zc (((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = aux_sym_4518 Finset.univ (Sum.elim
        (fun π => zmodNnrealDef_14 (w.sys P h_step_7542) n (σ' • st (e.up π)) (σ' • st (e.lo π)) (E (e.up π)) (E (e.lo π)) (((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        (fun i => zmodPrimeNnrealDef_6 (w.sys P h_step_7542) n (σ' • st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ h_step_23204 := by
    intro u
    refine ⟨σ' • aux_sym_538 u, ?_, ?_⟩
    · obtain ⟨I, hI⟩ := h_step_8547 u
      exact ⟨I, AuxNs5947.of_nnreal_lem_478 hI σ'⟩
    · have h1 := aux_sym_1439 u.castSucc
      rw [aux_eq_lem_9171, aux_sym_8786, aux_sym_10020.aux_sym_7451, aux_sym_903] at h1
      exact h1
  have h_step_36425 : ∃ e₀ : (w.core P).W'.M.F, AuxNs3134 e₀ ∧
      zc (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = aux_sym_4518 Finset.univ
        (fun π => zmodNnrealDef_14 (w.sys P h_step_7542) n (auxDef_5939 n fun _ => lo.toNNReal) 0 (E (e.up π)) (E (e.lo π)) (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ⊞₂ e₀ := by
    refine ⟨lo.toNNReal • ev, ?_, ?_⟩
    · obtain ⟨I, hI⟩ := aux_sym_398
      exact ⟨I, AuxNs5947.of_nnreal_lem_478 hI lo.toNNReal⟩
    · have h1 := aux_sym_1439 (Fin.last k)
      rw [aux_eq_lem_1384, hgl, aux_sym_10020.aux_sym_7451, h_step_26231] at h1
      exact h1
  have hsum : ∑ t ∈ insert (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))), aux_sym_2804 (zc t) ≤
      σ' * ∑ u, (aux_sym_2804 (x u) + δ₁) + lo * (aux_sym_2804 x₀ + δ₂) := by
    rw [← hC]
    refine (Finset.sum_image_le_of_nonneg fun t _ => aux_sym_6881 _).trans ?_
    simp only [aux_sym_1439]
    rw [Fin.sum_univ_castSucc, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun u _ => ?_) ?_
    · rw [aux_sym_8786, aux_sym_10020.aux_eq_lem_14871]
      refine mul_le_mul_of_nonneg_left ?_ σ'.2
      have h1 := AuxNs423.dist_le_lem_234 ((w.core P).aux_decl_62 (aux_sym_4518 Finset.univ (Sum.elim
        (fun π => zmodNnrealDef_14 (w.sys P h_step_7542) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) (((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        (fun i => zmodPrimeNnrealDef_6 (w.sys P h_step_7542) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ aux_sym_538 u)) (x u)
      rw [((w.core P).aux_eq_lem_14581 _ (aux_sym_538 u)).2, dist_comm] at h1
      linarith [hxu u]
    · rw [hgl, aux_sym_10020.aux_eq_lem_14871, h_step_21306]
      refine mul_le_mul_of_nonneg_left ?_ h_step_54627
      have h1 := AuxNs423.dist_le_lem_234 ((w.core P).aux_decl_62 (aux_sym_4518 Finset.univ
        (fun π => zmodNnrealDef_14 (w.sys P h_step_7542) n (auxDef_5939 n fun _ => 1) 0 (E (e.up π)) (E (e.lo π)) (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ⊞₂ ev)) x₀
      rw [((w.core P).aux_eq_lem_14581 _ ev).2, dist_comm] at h1
      linarith [hxv]
  have h_step_7629 : 8 * √(n : ℝ) * aux_sym_2804 (aux_sym_312 (P : ℕ) (insert (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
      zc (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ≤ (P : ℕ) := by
    refine le_trans ?_ h_step_34892
    exact mul_le_mul_of_nonneg_left ((sum_le_of_zmod_prime_lem_2 _ zc _).trans hsum) (by positivity)
  have key := MeasurableMeasureNs41.zmod_finset_le_of_prime_lem_5 w e st n hst h_step_46747 hle hsupp hlo hlh hhi hs1 P h_step_7542 hLp E hE hk ν
    h_step_30667 σ' h_step_41347 zc h_step_18691 v₀ hv₀ h_step_36425 s aux_sym_4750 h_step_6090 hp h_step_7629
  rw [← hC] at key
  obtain ⟨d, hdc, hdl⟩ : ∃ d : Fin (k + 1) → ℝ, (∀ u : Fin k, d u.castSucc = δ + σ' * δ₁) ∧
      d (Fin.last k) = δ + lo * δ₂ :=
    ⟨Fin.snoc (α := fun _ => ℝ) (fun _ => δ + σ' * δ₁) (δ + lo * δ₂), fun u => by simp, by simp⟩
  have hd : ∀ v, dist (z (auxDef_5004 P (aux_decl_114 ν v₀) v)) ((w.core P).aux_decl_62 (zc (((aux_decl_114 ν v₀ v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) ≤ d v := by
    intro v
    induction v using Fin.lastCases with
    | last =>
      rw [aux_sym_1439, hgl, Core.eq_of_nnreal_lem_250, hdl]
      refine (dist_triangle _ (lo.toNNReal • x₀) _).trans ?_
      rw [aux_sym_10020.dist_eq_of_nnreal_lem, h_step_21306]
      exact add_le_add hz₀ (mul_le_mul_of_nonneg_left hxv h_step_54627)
    | cast u =>
      rw [aux_sym_1439, aux_sym_8786, Core.eq_of_nnreal_lem_250, hdc]
      refine (dist_triangle _ (σ' • x u) _).trans ?_
      rw [aux_sym_10020.dist_eq_of_nnreal_lem]
      exact add_le_add (hz u) (mul_le_mul_of_nonneg_left (hxu u) σ'.2)
  have h_step_7688 := zmod_finset_le_of_prime_lem_4 w P (aux_decl_114 ν v₀) s zc _ key z d hd y hy
  have h_step_2851 : ∑ v, d v = (k + 1) * δ + k * σ' * δ₁ + lo * δ₂ := by
    rw [Fin.sum_univ_castSucc, hdl]
    have h1 : ∑ u : Fin k, d u.castSucc = ∑ _u : Fin k, (δ + σ' * δ₁) := Finset.sum_congr rfl fun u _ => hdc u
    rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [h_step_2851, hC] at h_step_7688
  have h_step_36189 : 0 ≤ δ₃ := dist_nonneg.trans hy
  have hm := mul_le_mul_of_nonneg_left hsum h_step_36189
  linarith

end aux_sym_10207.AuxNs124.MeasureZmodNs78
