module
public import Proofs.Matrix.MatrixTendstoEventuallyIff
public import Proofs.Matrix.MatrixTendstoNhdsLe8

@[expose] public section

open Filter Topology
open scoped ENNReal aux_sym_4249.aux_sym_3498
noncomputable section
namespace aux_sym_4249
universe u
open AuxStruct26 AuxStruct26.Sub

namespace aux_sym_8988
variable {R : Type} [CommRing R] {A : Type} {M : AuxStruct328.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

def aux_sym_38 (U V : A → M.toAuxStruct26.Sub Unit) (ι : Type) [Fintype ι] : Set (M.toAuxStruct26.Sub ι × M.toAuxStruct26.Sub ι) :=
  closure (Set.range fun e : aux_sym_8988 R A ι => (e.eval U, e.eval V))

def aux_decl_224 (U : A → M.toAuxStruct26.Sub Unit) (ι : Type) [Fintype ι] : Set (M.toAuxStruct26.Sub ι) := {S | (S, S) ∈ aux_sym_38 U U ι}

def AuxNs2406 (U V : A → M.toAuxStruct26.Sub Unit) : Prop :=
  ∀ (ι : Type) [Fintype ι] (e e' : aux_sym_8988 R A ι), M.rel (e.eval V) (e'.eval V) = M.rel (e.eval U) (e'.eval U)

variable {U V : A → M.toAuxStruct26.Sub Unit} {S S' T T' : M.toAuxStruct26.Sub ι} {B B' : M.toAuxStruct26.Sub κ}

theorem eval_mem_lem_2 (e : aux_sym_8988 R A ι) : (e.eval U, e.eval V) ∈ aux_sym_38 U V ι :=
  subset_closure ⟨e, rfl⟩

theorem aux_mem_lem_2424 (a : A) : ((U a).pow ι, (V a).pow ι) ∈ aux_sym_38 U V ι := by
  obtain ⟨e, he⟩ := aux_lem_5412.{u} (R := R) a ι
  simpa only [he] using eval_mem_lem_2 (U := U) (V := V) e

theorem tendsto_nhds_iff_lem : (S, S') ∈ aux_sym_38 U V ι ↔ ∃ e : ℕ → aux_sym_8988 R A ι,
    Tendsto (fun n => (e n).eval U) atTop (𝓝 S) ∧ Tendsto (fun n => (e n).eval V) atTop (𝓝 S') := by
  rw [aux_sym_38, mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨x, hx, hlim⟩
    choose e he using hx
    have hx' : x = fun n => ((e n).eval U, (e n).eval V) := funext fun n => (he n).symm
    subst hx'
    exact ⟨e, (continuous_fst.tendsto _).comp hlim, (continuous_snd.tendsto _).comp hlim⟩
  · rintro ⟨e, h1, h2⟩
    exact ⟨fun n => ((e n).eval U, (e n).eval V), fun n => ⟨e n, rfl⟩, h1.prodMk_nhds h2⟩

theorem aux_mem_lem_1539 (h : (S, S') ∈ aux_sym_38 U V ι) (h' : (B, B') ∈ aux_sym_38 U V κ) :
    (S.aux_sym_6126 B, S'.aux_sym_6126 B') ∈ aux_sym_38 U V (ι ⊕ κ) := by
  obtain ⟨e, h1, h2⟩ := tendsto_nhds_iff_lem.1 h
  obtain ⟨e', h_step_48525, h2'⟩ := tendsto_nhds_iff_lem.1 h'
  exact tendsto_nhds_iff_lem.2 ⟨fun n => .aux_sym_6126 (e n) (e' n), aux_sym_3498.tendsto_nhds_lem_159 h1 h_step_48525,
      aux_sym_3498.tendsto_nhds_lem_159 h2 h2'⟩

theorem mem_of_matrix_lem_4 {t : Matrix κ ι R} (ht : AuxNs3403 t) (h : (S, S') ∈ aux_sym_38 U V ι) :
    (S.map t, S'.map t) ∈ aux_sym_38 U V κ := by
  obtain ⟨e, h1, h2⟩ := tendsto_nhds_iff_lem.1 h
  exact tendsto_nhds_iff_lem.2 ⟨fun n => .map t ht (e n), aux_sym_3498.tendsto_nhds_of_matrix_lem t h1,
      aux_sym_3498.tendsto_nhds_of_matrix_lem t h2⟩

theorem mem_of_matrix_lem_16 (t : Matrix κ ι R) (h : (S, S') ∈ aux_sym_38 U V ι) (h' : (B, B') ∈ aux_sym_38 U V κ) :
    (S ⊓ B.aux_sym_254 t, S' ⊓ B'.aux_sym_254 t) ∈ aux_sym_38 U V ι := by
  obtain ⟨e, h1, h2⟩ := tendsto_nhds_iff_lem.1 h
  obtain ⟨e', h_step_48525, h2'⟩ := tendsto_nhds_iff_lem.1 h'
  exact tendsto_nhds_iff_lem.2 ⟨fun n => .aux_sym_7234 t (e n) (e' n),
      aux_sym_3498.tendsto_nhds_lem_5 h1 (aux_sym_3498.tendsto_nhds_of_matrix_lem_2 t h_step_48525),
    aux_sym_3498.tendsto_nhds_lem_5 h2 (aux_sym_3498.tendsto_nhds_of_matrix_lem_2 t h2')⟩

theorem mem_of_matrix_lem_11 (t : Matrix κ ι R) (h : (S, S') ∈ aux_sym_38 U V ι) (h' : (B, B') ∈ aux_sym_38 U V κ) :
    (S.map t ⊔ B, S'.map t ⊔ B') ∈ aux_sym_38 U V κ := by
  classical
  simpa only [Sub.matrix_eq_lem_72, Sub.aux_lem_78] using
    mem_of_matrix_lem_4 (matrix_lem_91 t) (aux_mem_lem_1539 h h')

theorem mem_of_matrix_lem_41 [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (aux_sym_1270 : t * s = 1)
    (h : (S, S') ∈ aux_sym_38 U V ι) : (S.aux_sym_254 s, S'.aux_sym_254 s) ∈ aux_sym_38 U V κ := by
  have ht : AuxNs3403 t := matrix_iff_lem_13.2 ⟨s, aux_sym_1270⟩
  have hle : ∀ X : M.toAuxStruct26.Sub ι, X.map t ⊓ X.aux_sym_254 s = X.aux_sym_254 s := fun X =>
    inf_eq_right.2 fun y hy => ⟨_, hy, by rw [aux_sym_2966, aux_sym_1270, aux_sym_324]⟩
  simpa only [hle] using mem_of_matrix_lem_16 s (mem_of_matrix_lem_4 ht h) h

theorem aux_mem_lem_1950 (h : (S, S') ∈ aux_sym_38 U V ι) (h' : (T, T') ∈ aux_sym_38 U V ι) :
    (S ⊔ T, S' ⊔ T') ∈ aux_sym_38 U V ι := by
  classical
  simpa only [Sub.aux_lem_78] using mem_of_matrix_lem_11 (1 : Matrix ι ι R) h h'

theorem aux_mem_lem_2120 (h : (S, S') ∈ aux_sym_38 U V ι) (h' : (T, T') ∈ aux_sym_38 U V ι) :
    (S ⊓ T, S' ⊓ T') ∈ aux_sym_38 U V ι := by
  classical
  simpa only [Sub.aux_lem_27450] using mem_of_matrix_lem_16 (1 : Matrix ι ι R) h h'

theorem aux_le_lem_3819 (hUV : ∀ a, U a ≤ V a) (h : (S, S') ∈ aux_sym_38 U V ι) : S ≤ S' :=
  closure_minimal (Set.range_subset_iff.2 fun e => aux_sym_1237 hUV e) aux_sym_3498.aux_sym_320 h

theorem aux_iff_lem_2051 : S ∈ aux_decl_224 U ι ↔ ∃ e : ℕ → aux_sym_8988 R A ι, Tendsto (fun n => (e n).eval U) atTop (𝓝 S) := by
  show (S, S) ∈ aux_sym_38 U U ι ↔ _
  exact tendsto_nhds_iff_lem.trans (exists_congr fun _ => and_self_iff)

theorem aux_lem_8976 : IsClosed (aux_decl_224 U ι) :=
  isClosed_closure.preimage (continuous_id.prodMk continuous_id)

theorem aux_mem_lem_1562 {f : A → A} (h : (S, S') ∈ aux_sym_38 V (U ∘ f) ι) : S' ∈ aux_decl_224 U ι := by
  obtain ⟨e, -, h2⟩ := tendsto_nhds_iff_lem.1 h
  exact aux_iff_lem_2051.2 ⟨fun n => (e n).auxDef_3046 f, by simpa only [eval_eq_lem_83] using h2⟩

theorem eval_lt_of_ennreal_nnreal_lem (h : S ∈ aux_decl_224 U ι) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ e : aux_sym_8988 R A ι, edist S (e.eval U) < ε := by
  obtain ⟨e, he⟩ := aux_iff_lem_2051.1 h
  obtain ⟨n, hn⟩ := (EMetric.tendsto_nhds.1 he ε hε).exists
  exact ⟨e n, by rw [edist_comm]; exact hn⟩

namespace AuxNs2406

theorem aux_lem_343 (hI : AuxNs2406 U V) (h : (S, S') ∈ aux_sym_38 U V ι) (h' : (T, T') ∈ aux_sym_38 U V ι) :
    M.rel S' T' = M.rel S T := by
  obtain ⟨e, h1, h2⟩ := tendsto_nhds_iff_lem.1 h
  obtain ⟨e', h_step_48525, h2'⟩ := tendsto_nhds_iff_lem.1 h'
  refine tendsto_nhds_unique (aux_sym_3498.tendsto_nhds_lem_214 h2 h2') ?_
  simpa only [hI ι] using aux_sym_3498.tendsto_nhds_lem_214 h1 h_step_48525

theorem aux_eq_lem_194 (hI : AuxNs2406 U V) (h : (S, S') ∈ aux_sym_38 U V ι) (h' : (T, T') ∈ aux_sym_38 U V ι) :
    edist S' T' = edist S T := by
  rw [aux_sym_3498.aux_eq_lem_3077, aux_sym_3498.aux_eq_lem_3077, hI.aux_lem_343 h h', hI.aux_lem_343 h' h]

theorem aux_sym_85 (hI : AuxNs2406 U V) (h : (S, S') ∈ aux_sym_38 U V ι) (h' : (T, T') ∈ aux_sym_38 U V ι) : S' ≤ T' ↔ S ≤ T := by
  have key : ∀ X Y : M.toAuxStruct26.Sub ι, X ≤ Y ↔ M.rel X Y = 0 := fun _ _ => ⟨M.aux_sym_7315, M.strict⟩
  rw [key, key, hI.aux_lem_343 h h']

theorem aux_lem_392 (hI : AuxNs2406 U V) (h : (S, S') ∈ aux_sym_38 U V ι) (h' : (S, T') ∈ aux_sym_38 U V ι) : S' = T' :=
  edist_eq_zero.1 (by rw [hI.aux_eq_lem_194 h h', edist_self])

theorem aux_mem_lem_2107 (hI : AuxNs2406 U V) (h : S ∈ aux_decl_224 U ι) : ∃ S', (S, S') ∈ aux_sym_38 U V ι := by
  obtain ⟨e, he⟩ := aux_iff_lem_2051.1 h
  have hc : CauchySeq fun n => (e n).eval V := by
    refine EMetric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.1 he.cauchySeq ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [hI.aux_eq_lem_194 (eval_mem_lem_2 (e m)) (eval_mem_lem_2 (e n))]
    exact hN m hm n hn
  obtain ⟨S', hS'⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨S', tendsto_nhds_iff_lem.2 ⟨e, he, hS'⟩⟩

theorem aux_mem_lem_501 (hI : AuxNs2406 U V) {f : A → A} {S'' : M.toAuxStruct26.Sub ι} (h : (S, S') ∈ aux_sym_38 U (U ∘ f) ι)
    (h' : (S', S'') ∈ aux_sym_38 U V ι) : (S, S'') ∈ aux_sym_38 U (V ∘ f) ι := by
  obtain ⟨e, h1, h2⟩ := tendsto_nhds_iff_lem.1 h
  refine tendsto_nhds_iff_lem.2 ⟨e, h1, ?_⟩
  rw [tendsto_iff_edist_tendsto_0] at h2 ⊢
  have key : ∀ n, edist ((e n).eval (V ∘ f)) S'' = edist ((e n).eval (U ∘ f)) S' := fun n => by
    simpa only [eval_eq_lem_83] using hI.aux_eq_lem_194 (eval_mem_lem_2 ((e n).auxDef_3046 f)) h'
  simpa only [key] using h2
end AuxNs2406
end aux_sym_8988

end aux_sym_4249
