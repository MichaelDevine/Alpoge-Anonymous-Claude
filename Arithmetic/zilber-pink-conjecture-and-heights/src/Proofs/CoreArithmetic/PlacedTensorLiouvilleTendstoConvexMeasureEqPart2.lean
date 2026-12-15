module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart13

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace CoreArithmeticTendstoNs
variable {R : Type} [CommRing R] {M : CoreArithmeticNs3872.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem convex_measure_eq_zero_lem_780 (A B C : M.toCoreArithmeticNs170.Sub ι) :
    M.rel A C + M.rel C A ≤ M.rel A B + M.rel B A + (M.rel B C + M.rel C B) := by
  calc M.rel A C + M.rel C A ≤ (M.rel A B + M.rel B C) + (M.rel C B + M.rel B A) :=
        add_le_add (M.convex_measure_le_lem_2974 _ _ _) (M.convex_measure_le_lem_2974 _ _ _)
    _ = M.rel A B + M.rel B A + (M.rel B C + M.rel C B) := by ring

theorem convex_measure_eq_lem_270 {A B : M.toCoreArithmeticNs170.Sub ι} (h : M.rel A B + M.rel B A = 0) : A = B := by
  obtain ⟨h1, h2⟩ := add_eq_zero.1 h
  exact le_antisymm (M.strict h1) (M.strict h2)

scoped instance h_step_hyp_13626 : EMetricSpace (M.toCoreArithmeticNs170.Sub ι) where
  edist A B := M.rel A B + M.rel B A
  edist_self A := by simp [M.convex_measure_eq_zero_lem_766 le_rfl]
  edist_comm A B := add_comm _ _
  edist_triangle := convex_measure_eq_zero_lem_780
  eq_of_edist_eq_zero := convex_measure_eq_lem_270

theorem core_arithmetic_le_lem_1270 (A B : M.toCoreArithmeticNs170.Sub ι) : edist A B = M.rel A B + M.rel B A := rfl

theorem core_arithmetic_le_lem_2024 (A B : M.toCoreArithmeticNs170.Sub ι) : M.rel A B ≤ edist A B := le_self_add

theorem tendsto_iff_lem_12 (A B : M.toCoreArithmeticNs170.Sub ι) : M.rel A B ≤ edist B A := le_add_self

theorem tendsto_iff_lem_6 {α : Type*} {l : Filter α} {A : α → M.toCoreArithmeticNs170.Sub ι} {B : M.toCoreArithmeticNs170.Sub ι} :
    Tendsto A l (𝓝 B) ↔ Tendsto (fun x => M.rel (A x) B + M.rel B (A x)) l (𝓝 0) :=
  _root_.tendsto_iff_edist_tendsto_0

theorem core_arithmetic_le_of_cont_lem_2 : Continuous fun p : M.toCoreArithmeticNs170.Sub ι × M.toCoreArithmeticNs170.Sub ι => M.rel p.1 p.2 := by
  refine _root_.continuous_of_le_add_edist 2 (by norm_num) fun p q => ?_
  have h1 : edist p.1 q.1 ≤ edist p q := Prod.edist_eq p q ▸ le_max_left _ _
  have h2 : edist p.2 q.2 ≤ edist p q := Prod.edist_eq p q ▸ le_max_right _ _
  calc M.rel p.1 p.2 ≤ M.rel p.1 q.1 + (M.rel q.1 q.2 + M.rel q.2 p.2) :=
        (M.convex_measure_le_lem_2974 _ q.1 _).trans (by gcongr; exact M.convex_measure_le_lem_2974 _ _ _)
    _ ≤ edist p q + (M.rel q.1 q.2 + edist p q) := by
        gcongr
        exacts [(core_arithmetic_le_lem_2024 _ _).trans h1, (tendsto_iff_lem_12 _ _).trans h2]
    _ = M.rel q.1 q.2 + 2 * edist p q := by ring

theorem cont_prop_lem_84 {f : M.toCoreArithmeticNs170.Sub ι → M.toCoreArithmeticNs170.Sub κ}
    (h : ∀ A B, M.rel (f A) (f B) ≤ M.rel A B) : Continuous f :=
  (LipschitzWith.of_edist_le fun A B => add_le_add (h A B) (h B A)).continuous

theorem core_arithmetic_eq_of_cont_lem_10 {μ : Type} [Fintype μ]
    {f : M.toCoreArithmeticNs170.Sub ι → M.toCoreArithmeticNs170.Sub κ → M.toCoreArithmeticNs170.Sub μ}
    (h : ∀ A A' B B', M.rel (f A B) (f A' B') ≤ M.rel A A' + M.rel B B') :
    Continuous fun p : M.toCoreArithmeticNs170.Sub ι × M.toCoreArithmeticNs170.Sub κ => f p.1 p.2 := by
  refine (show LipschitzWith 2 _ from fun p q => ?_).continuous
  have h1 : edist p.1 q.1 ≤ edist p q := Prod.edist_eq p q ▸ le_max_left _ _
  have h2 : edist p.2 q.2 ≤ edist p q := Prod.edist_eq p q ▸ le_max_right _ _
  calc edist (f p.1 p.2) (f q.1 q.2) ≤ edist p.1 q.1 + edist p.2 q.2 := by
        rw [core_arithmetic_le_lem_1270, core_arithmetic_le_lem_1270, core_arithmetic_le_lem_1270]
        calc _ ≤ M.rel p.1 q.1 + M.rel p.2 q.2 + (M.rel q.1 p.1 + M.rel q.2 p.2) :=
              add_le_add (h _ _ _ _) (h _ _ _ _)
          _ = _ := by ring
    _ ≤ edist p q + edist p q := add_le_add h1 h2
    _ = (2 : NNReal) * edist p q := by rw [ENNReal.coe_ofNat, two_mul]

theorem cont_matrix_eq_lem (t : Matrix κ ι R) : Continuous (CoreArithmeticNs170.Sub.map (M := M.toCoreArithmeticNs170) t) :=
  cont_prop_lem_84 fun A B => M.convex_measure_le_of_mono_lem t A B

theorem cont_eq_of_matrix_lem_2 (t : Matrix κ ι R) : Continuous (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (M := M.toCoreArithmeticNs170) t) :=
  cont_prop_lem_84 fun A B => M.matrix_linear_le_of_matrix_lem_42 t A B

theorem cont_eq_lem_12 : Continuous fun p : M.toCoreArithmeticNs170.Sub ι × M.toCoreArithmeticNs170.Sub ι => p.1 ⊓ p.2 :=
  core_arithmetic_eq_of_cont_lem_10 (f := fun A B => A ⊓ B) fun _ _ _ _ => M.core_arithmetic_le_lem_6790 _ _ _ _

theorem cont_eq_lem_2 : Continuous fun p : M.toCoreArithmeticNs170.Sub ι × M.toCoreArithmeticNs170.Sub ι => p.1 ⊔ p.2 :=
  core_arithmetic_eq_of_cont_lem_10 (f := fun A B => A ⊔ B) fun _ _ _ _ => M.core_arithmetic_le_lem_1324 _ _ _ _

theorem tendsto_eq_of_cont_lem_6 : Continuous fun p : M.toCoreArithmeticNs170.Sub ι × M.toCoreArithmeticNs170.Sub κ => p.1.convex_measure_eq_lem_4092 p.2 :=
  core_arithmetic_eq_of_cont_lem_10 (f := fun A B => A.convex_measure_eq_lem_4092 B) fun _ _ _ _ => (M.core_arithmetic_eq_lem_420 _ _ _ _).le

section Tendsto
variable {α : Type*} {l : Filter α} {A A' : α → M.toCoreArithmeticNs170.Sub ι} {S S' : M.toCoreArithmeticNs170.Sub ι}
  {B : α → M.toCoreArithmeticNs170.Sub κ} {T : M.toCoreArithmeticNs170.Sub κ}

theorem tendsto_eq_lem_432 (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => M.rel (A x) (A' x)) l (𝓝 (M.rel S S')) :=
  (core_arithmetic_le_of_cont_lem_2.tendsto (S, S')).comp (h.prodMk_nhds h')

theorem matrix_tendsto_eq_lem (t : Matrix κ ι R) (h : Tendsto A l (𝓝 S)) :
    Tendsto (fun x => (A x).map t) l (𝓝 (S.map t)) :=
  ((cont_matrix_eq_lem t).tendsto S).comp h

theorem tendsto_eq_of_matrix_lem (t : Matrix κ ι R) (h : Tendsto B l (𝓝 T)) :
    Tendsto (fun x => (B x).tensorLiouvilleDef_10 t) l (𝓝 (T.tensorLiouvilleDef_10 t)) :=
  ((cont_eq_of_matrix_lem_2 t).tendsto T).comp h

theorem tendsto_eq_lem_8 (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => A x ⊓ A' x) l (𝓝 (S ⊓ S')) :=
  (cont_eq_lem_12.tendsto (S, S')).comp (h.prodMk_nhds h')

theorem tendsto_eq_lem_302 (h : Tendsto A l (𝓝 S)) (h' : Tendsto B l (𝓝 T)) :
    Tendsto (fun x => (A x).convex_measure_eq_lem_4092 (B x)) l (𝓝 (S.convex_measure_eq_lem_4092 T)) :=
  by
    have hc := ((tendsto_eq_of_cont_lem_6 (M := M) (ι := ι) (κ := κ)).tendsto (S, T)).comp
      (h.prodMk_nhds h')
    simp only [Function.comp_def] at hc
    exact hc
end Tendsto

theorem closed_abs_eq_zero_lem : IsClosed {p : M.toCoreArithmeticNs170.Sub ι × M.toCoreArithmeticNs170.Sub ι | p.1 ≤ p.2} := by
  have h : ∀ p : M.toCoreArithmeticNs170.Sub ι × M.toCoreArithmeticNs170.Sub ι, p.1 ≤ p.2 ↔ M.rel p.1 p.2 = 0 :=
    fun p => ⟨M.convex_measure_eq_zero_lem_766, M.strict⟩
  simp_rw [h]
  exact isClosed_eq core_arithmetic_le_of_cont_lem_2 continuous_const

private theorem tendsto_exists_lem_22 {u : ℕ → M.toCoreArithmeticNs170.Sub ι} (hu : CauchySeq u) :
    ∃ E, Tendsto u atTop (𝓝 E) := by
  obtain ⟨E, hE⟩ := M.complete.tendsto_eq_lem_416 u fun ε hε => by
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.1 hu ε hε
    exact ⟨N, fun m hm n hn => (core_arithmetic_le_lem_2024 _ _).trans (hN m hm n hn).le⟩
  exact ⟨E, tendsto_iff_lem_6.2 hE⟩

theorem tendsto_exists_of_sum_lem (u : ℕ → M.toCoreArithmeticNs170.Sub ι) (h : ∑' j, edist (u j) (u (j + 1)) ≠ ∞) :
    ∃ E, Tendsto u atTop (𝓝 E) :=
  tendsto_exists_lem_22 (cauchySeq_of_edist_le_of_tsum_ne_top _ (fun _ => le_rfl) h)

scoped instance convex_measure_eq_lem_5746 : CompleteSpace (M.toCoreArithmeticNs170.Sub ι) :=
  EMetric.complete_of_cauchySeq_tendsto fun _ hu => tendsto_exists_lem_22 hu
end CoreArithmeticTendstoNs

end PlacedTensorLiouville
