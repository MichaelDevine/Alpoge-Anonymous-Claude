module

public import Proofs.Topology.TendstoEventuallyNhdsLe11

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace aux_sym_4249
universe u

namespace aux_sym_3498
variable {R : Type} [CommRing R] {M : AuxStruct328.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem aux_le_lem_7107 (A B C : M.toAuxStruct26.Sub ι) :
    M.rel A C + M.rel C A ≤ M.rel A B + M.rel B A + (M.rel B C + M.rel C B) := by
  calc M.rel A C + M.rel C A ≤ (M.rel A B + M.rel B C) + (M.rel C B + M.rel B A) :=
        add_le_add (M.aux_le_lem_7259 _ _ _) (M.aux_le_lem_7259 _ _ _)
    _ = M.rel A B + M.rel B A + (M.rel B C + M.rel C B) := by ring

theorem aux_eq_lem_553 {A B : M.toAuxStruct26.Sub ι} (h : M.rel A B + M.rel B A = 0) : A = B := by
  obtain ⟨h1, h2⟩ := add_eq_zero.1 h
  exact le_antisymm (M.strict h1) (M.strict h2)

scoped instance h_step_12031 : EMetricSpace (M.toAuxStruct26.Sub ι) where
  edist A B := M.rel A B + M.rel B A
  edist_self A := by simp [M.aux_sym_7315 le_rfl]
  edist_comm A B := add_comm _ _
  edist_triangle := aux_le_lem_7107
  eq_of_edist_eq_zero := aux_eq_lem_553

theorem aux_eq_lem_3077 (A B : M.toAuxStruct26.Sub ι) : edist A B = M.rel A B + M.rel B A := rfl

theorem aux_le_lem_3030 (A B : M.toAuxStruct26.Sub ι) : M.rel A B ≤ edist A B := le_self_add

theorem aux_le_lem_7354 (A B : M.toAuxStruct26.Sub ι) : M.rel A B ≤ edist B A := le_add_self

theorem tendsto_nhds_iff_of_filter_lem {α : Type*} {l : Filter α} {A : α → M.toAuxStruct26.Sub ι} {B : M.toAuxStruct26.Sub ι} :
    Tendsto A l (𝓝 B) ↔ Tendsto (fun x => M.rel (A x) B + M.rel B (A x)) l (𝓝 0) :=
  _root_.tendsto_iff_edist_tendsto_0

theorem continuous_lem_128 : Continuous fun p : M.toAuxStruct26.Sub ι × M.toAuxStruct26.Sub ι => M.rel p.1 p.2 := by
  refine _root_.continuous_of_le_add_edist 2 (by norm_num) fun p q => ?_
  have h1 : edist p.1 q.1 ≤ edist p q := Prod.edist_eq p q ▸ le_max_left _ _
  have h2 : edist p.2 q.2 ≤ edist p q := Prod.edist_eq p q ▸ le_max_right _ _
  calc M.rel p.1 p.2 ≤ M.rel p.1 q.1 + (M.rel q.1 q.2 + M.rel q.2 p.2) :=
        (M.aux_le_lem_7259 _ q.1 _).trans (by gcongr; exact M.aux_le_lem_7259 _ _ _)
    _ ≤ edist p q + (M.rel q.1 q.2 + edist p q) := by
        gcongr
        exacts [(aux_le_lem_3030 _ _).trans h1, (aux_le_lem_7354 _ _).trans h2]
    _ = M.rel q.1 q.2 + 2 * edist p q := by ring

theorem continuous_lem_188 {f : M.toAuxStruct26.Sub ι → M.toAuxStruct26.Sub κ}
    (h : ∀ A B, M.rel (f A) (f B) ≤ M.rel A B) : Continuous f :=
  (LipschitzWith.of_edist_le fun A B => add_le_add (h A B) (h B A)).continuous

theorem continuous_lem_148 {μ : Type} [Fintype μ]
    {f : M.toAuxStruct26.Sub ι → M.toAuxStruct26.Sub κ → M.toAuxStruct26.Sub μ}
    (h : ∀ A A' B B', M.rel (f A B) (f A' B') ≤ M.rel A A' + M.rel B B') :
    Continuous fun p : M.toAuxStruct26.Sub ι × M.toAuxStruct26.Sub κ => f p.1 p.2 := by
  refine (show LipschitzWith 2 _ from fun p q => ?_).continuous
  have h1 : edist p.1 q.1 ≤ edist p q := Prod.edist_eq p q ▸ le_max_left _ _
  have h2 : edist p.2 q.2 ≤ edist p q := Prod.edist_eq p q ▸ le_max_right _ _
  calc edist (f p.1 p.2) (f q.1 q.2) ≤ edist p.1 q.1 + edist p.2 q.2 := by
        rw [aux_eq_lem_3077, aux_eq_lem_3077, aux_eq_lem_3077]
        calc _ ≤ M.rel p.1 q.1 + M.rel p.2 q.2 + (M.rel q.1 p.1 + M.rel q.2 p.2) :=
              add_le_add (h _ _ _ _) (h _ _ _ _)
          _ = _ := by ring
    _ ≤ edist p q + edist p q := add_le_add h1 h2
    _ = (2 : NNReal) * edist p q := by rw [ENNReal.coe_ofNat, two_mul]

theorem continuous_of_matrix_lem (t : Matrix κ ι R) : Continuous (AuxStruct26.Sub.map (M := M.toAuxStruct26) t) :=
  continuous_lem_188 fun A B => M.aux_le_lem_1306 t A B

theorem continuous_of_matrix_lem_2 (t : Matrix κ ι R) : Continuous (AuxStruct26.Sub.aux_sym_254 (M := M.toAuxStruct26) t) :=
  continuous_lem_188 fun A B => M.le_of_matrix_lem_122 t A B

theorem continuous_lem_5 : Continuous fun p : M.toAuxStruct26.Sub ι × M.toAuxStruct26.Sub ι => p.1 ⊓ p.2 :=
  continuous_lem_148 (f := fun A B => A ⊓ B) fun _ _ _ _ => M.aux_le_lem_10618 _ _ _ _

theorem continuous_lem : Continuous fun p : M.toAuxStruct26.Sub ι × M.toAuxStruct26.Sub ι => p.1 ⊔ p.2 :=
  continuous_lem_148 (f := fun A B => A ⊔ B) fun _ _ _ _ => M.aux_le_lem_1911 _ _ _ _

theorem continuous_lem_158 : Continuous fun p : M.toAuxStruct26.Sub ι × M.toAuxStruct26.Sub κ => p.1.aux_sym_6126 p.2 :=
  continuous_lem_148 (f := fun A B => A.aux_sym_6126 B) fun _ _ _ _ => (M.aux_eq_lem_368 _ _ _ _).le

section Tendsto
variable {α : Type*} {l : Filter α} {A A' : α → M.toAuxStruct26.Sub ι} {S S' : M.toAuxStruct26.Sub ι}
  {B : α → M.toAuxStruct26.Sub κ} {T : M.toAuxStruct26.Sub κ}

theorem tendsto_nhds_lem_214 (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => M.rel (A x) (A' x)) l (𝓝 (M.rel S S')) :=
  (continuous_lem_128.tendsto (S, S')).comp (h.prodMk_nhds h')

theorem tendsto_nhds_of_matrix_lem (t : Matrix κ ι R) (h : Tendsto A l (𝓝 S)) :
    Tendsto (fun x => (A x).map t) l (𝓝 (S.map t)) :=
  ((continuous_of_matrix_lem t).tendsto S).comp h

theorem tendsto_nhds_of_matrix_lem_2 (t : Matrix κ ι R) (h : Tendsto B l (𝓝 T)) :
    Tendsto (fun x => (B x).aux_sym_254 t) l (𝓝 (T.aux_sym_254 t)) :=
  ((continuous_of_matrix_lem_2 t).tendsto T).comp h

theorem tendsto_nhds_lem_5 (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => A x ⊓ A' x) l (𝓝 (S ⊓ S')) :=
  (continuous_lem_5.tendsto (S, S')).comp (h.prodMk_nhds h')

theorem tendsto_nhds_lem_159 (h : Tendsto A l (𝓝 S)) (h' : Tendsto B l (𝓝 T)) :
    Tendsto (fun x => (A x).aux_sym_6126 (B x)) l (𝓝 (S.aux_sym_6126 T)) :=
  by
    have hc := ((continuous_lem_158 (M := M) (ι := ι) (κ := κ)).tendsto (S, T)).comp
      (h.prodMk_nhds h')
    simp only [Function.comp_def] at hc
    exact hc
end Tendsto

theorem aux_sym_320 : IsClosed {p : M.toAuxStruct26.Sub ι × M.toAuxStruct26.Sub ι | p.1 ≤ p.2} := by
  have h : ∀ p : M.toAuxStruct26.Sub ι × M.toAuxStruct26.Sub ι, p.1 ≤ p.2 ↔ M.rel p.1 p.2 = 0 :=
    fun p => ⟨M.aux_sym_7315, M.strict⟩
  simp_rw [h]
  exact isClosed_eq continuous_lem_128 continuous_const

private theorem tendsto_nhds_exists_lem_7 {u : ℕ → M.toAuxStruct26.Sub ι} (hu : CauchySeq u) :
    ∃ E, Tendsto u atTop (𝓝 E) := by
  obtain ⟨E, hE⟩ := M.complete.aux_lem_21994 u fun ε hε => by
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.1 hu ε hε
    exact ⟨N, fun m hm n hn => (aux_le_lem_3030 _ _).trans (hN m hm n hn).le⟩
  exact ⟨E, tendsto_nhds_iff_of_filter_lem.2 hE⟩

theorem tendsto_nhds_exists_of_sum_lem (u : ℕ → M.toAuxStruct26.Sub ι) (h : ∑' j, edist (u j) (u (j + 1)) ≠ ∞) :
    ∃ E, Tendsto u atTop (𝓝 E) :=
  tendsto_nhds_exists_lem_7 (cauchySeq_of_edist_le_of_tsum_ne_top _ (fun _ => le_rfl) h)

scoped instance aux_lem_25329 : CompleteSpace (M.toAuxStruct26.Sub ι) :=
  EMetric.complete_of_cauchySeq_tendsto fun _ hu => tendsto_nhds_exists_lem_7 hu
end aux_sym_3498

end aux_sym_4249
