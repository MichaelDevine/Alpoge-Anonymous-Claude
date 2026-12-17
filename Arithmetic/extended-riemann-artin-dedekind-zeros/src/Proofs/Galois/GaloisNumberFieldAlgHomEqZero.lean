module

public import Proofs.Galois.GaloisNumberFieldAlgHom29
public import Proofs.Finset.FinsetCardListEq2
public import Proofs.Galois.GaloisNumberFieldAlgHom
public import Proofs.Galois.GaloisNumberField8

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace aux_sym_10207.AuxNs316.AuxNs4043
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_10207.AuxNs316

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem eq_zero_of_alg_hom_lem_41 {g : aux_sym_6503} {n R : ℕ} {aux_sym_5829 : ℕ → (L ≃ₐ[ℚ] L)} {ϑ : ℝ} (C : AuxNs6553 g n R aux_sym_5829 ϑ) :
    C.aux_sym_8338 0 = 0 := by
  funext τ k μ
  show (C.S 0 τ).aux_sym_3831 k μ = 0
  unfold AuxNs38.aux_sym_3831
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [C.aux_sym_6420 τ i, if_neg (by omega)]

theorem aux_eq_lem_16055 {w : AuxNs1686 L} {sc : AuxStruct286} {aux_sym_2847 : ℕ} {B : ℝ} (ℛ : AuxNs205 w sc aux_sym_2847 B) (a : aux_sym_4209 L)
    {q q' : ℕ} [NeZero q] [NeZero q'] (hq : q = q') (y : aux_sym_1797 → 𝓞 L) :
    ℛ.aux_sym_3555 a q (fun o => zmodDef_268 (w.aux_decl_33 1) q (y o)) = ℛ.aux_sym_3555 a q' (fun o => zmodDef_268 (w.aux_decl_33 1) q' (y o)) := by
  subst hq
  rfl

theorem aux_eq_lem_4684 {w : AuxNs1686 L} {q q' : ℕ} [NeZero q] [NeZero q'] (hq : q = q') (t : 𝓞 L) :
    aux_sym_1850 (w.aux_decl_33 1) (zmodDef_268 (w.aux_decl_33 1) q t) = aux_sym_1850 (w.aux_decl_33 1) (zmodDef_268 (w.aux_decl_33 1) q' t) := by
  subst hq
  rfl

theorem aux_lem_32279 {w : AuxNs1686 L} {q q' : ℕ} [NeZero q] [NeZero q'] (hq : q = q') (y : aux_sym_1797 → 𝓞 L)
    (hu : AuxNs2909 fun o => zmodDef_268 (w.aux_decl_33 1) q' (y o)) : AuxNs2909 fun o => zmodDef_268 (w.aux_decl_33 1) q (y o) := by
  subst hq
  exact hu

theorem aux_eq_lem_1917 {w : AuxNs1686 L} (G : AuxNs6046 (w.aux_decl_33 1) w.aux_sym_9065) (top : aux_sym_1797 → 𝓞 L) {k : ℕ} (hk : k < G.n) :
    (fun o => aux_sym_1850 (w.aux_decl_33 1) (zmodDef_268 (w.aux_decl_33 1) (G.aux_sym_10933 k) (G.small top k o))) = G.small top k := by
  funext o
  obtain ⟨d, hd⟩ : ∃ d, G.n - k = d + 1 := ⟨G.n - k - 1, by omega⟩
  have hk' : G.n - (d + 1) = k := by omega
  simp only [AuxNs6046.small, hd, AuxNs6046.auxDef_10113]
  rw [aux_eq_lem_4684 (w := w) (show G.aux_sym_10933 k = G.aux_sym_10933 (G.n - (d + 1)) by rw [hk']), aux_eq_lem_2846]

variable {w : AuxNs1686 L} {sc : AuxStruct286} {aux_sym_2847 : ℕ} {B : ℝ}

theorem aux_eq_lem_7891 (ℛ : AuxNs205 w sc aux_sym_2847 B) (G : AuxNs6046 (w.aux_decl_33 1) w.aux_sym_9065) (a : ℕ → aux_sym_4209 L) (aux_sym_9275 : ℕ → ℕ)
    [∀ j, NeZero (aux_sym_9275 j)] {v v' : ℕ → aux_sym_1797 → 𝓞 L} (aux_sym_6589 : ∀ j < G.n, v j = v' j) (h : ℕ) :
    finsetDef_205 ℛ G a aux_sym_9275 v h = finsetDef_205 ℛ G a aux_sym_9275 v' h := by
  unfold finsetDef_205 aux_sym_4518
  refine congrArg (List.foldr _ _) (List.map_congr_left fun j hj => ?_)
  rw [aux_sym_6589 j (Finset.mem_range.mp (Finset.mem_toList.mp hj))]

theorem of_alg_hom_lem_142 (ℛ : AuxNs205 w sc aux_sym_2847 B) (G : AuxNs6046 (w.aux_decl_33 1) w.aux_sym_9065) {c : ℕ} {g : aux_sym_6503} {p₀ : aux_sym_360 L}
    {aux_sym_5829 : ℕ → (L ≃ₐ[ℚ] L)} {m : ℕ} {ϑ : ℝ} (C : AuxNs6553 g m G.n aux_sym_5829 ϑ) (hm1 : 1 ≤ m) (hmn : m ≤ sc.n)
    (hF : AlgHomLogCardStruct w G c (AuxStruct286.depth sc m) g p₀ aux_sym_5829) (hT : ∀ r ≤ G.n, AuxNs5212 w sc aux_sym_2847 B m (C.aux_sym_8338 r))
    (aux_sym_9275 : ℕ → ℕ) [∀ j, NeZero (aux_sym_9275 j)] (v : ℕ → aux_sym_1797 → 𝓞 L)
    (hA : ∀ j < G.n, aux_sym_7570 w sc m (G.aux_sym_10933 j) ∧ aux_sym_7570 w sc m (aux_sym_9275 j))
    (hU : ∀ j < G.n, AuxNs2909 fun o => zmodDef_268 (w.aux_decl_33 1) (aux_sym_9275 j) (v j o))
    (hiv : ∀ j < G.n, (fun o => aux_sym_1850 (w.aux_decl_33 1) (zmodDef_268 (w.aux_decl_33 1) (aux_sym_9275 j) (v j o))) = v j)
    {k h : ℕ} (hk : k < G.n) (h1 : k ≤ h) (h2 : h ≤ k + 1) :
    w.AuxNs6522 (AuxStruct286.depth sc m) (algHomNnrealOptionDef G C k) (G.optionDef_64 v k (G.auxDef_1363 v h k))
      (finsetDef_205 ℛ G C.aux_sym_8338 aux_sym_9275 v h) := by
  obtain ⟨σ, hσ⟩ := FinsetCardNs14.finset_card_eq_lem_41 (Finset.range G.n)
  have h_step_11397 : ∀ i, σ i < G.n := fun i => Finset.mem_range.1 (FinsetCardNs14.mem_of_finset_lem_98 hσ i)
  let q : Fin (Finset.range G.n).card → ℕ := fun i => if σ i < h then G.aux_sym_10933 (σ i) else aux_sym_9275 (σ i)
  haveI aux_sym_2439 : ∀ i, NeZero (q i) := fun i => by
    show NeZero (ite _ _ _)
    split <;> infer_instance
  let X : ∀ i, aux_sym_1797 → aux_sym_8728 w.D (q i) := fun i o => zmodDef_268 (w.aux_decl_33 1) (q i) (G.auxDef_1363 v h (σ i) o)
  have h_step_18435 : ∀ i, (fun o => aux_sym_1850 (w.aux_decl_33 1) (X i o)) = G.auxDef_1363 v h (σ i) := by
    intro i
    funext o
    show aux_sym_1850 (w.aux_decl_33 1) (zmodDef_268 (w.aux_decl_33 1) (q i) (G.auxDef_1363 v h (σ i) o)) = _
    by_cases hi : σ i < h
    · rw [aux_eq_lem_4684 (show q i = G.aux_sym_10933 (σ i) from if_pos hi)]
      simp only [AuxNs6046.auxDef_1363, if_pos hi, aux_eq_lem_2846]
    · rw [aux_eq_lem_4684 (show q i = aux_sym_9275 (σ i) from if_neg hi)]
      simp only [AuxNs6046.auxDef_1363, if_neg hi]
      exact congrFun (hiv _ (h_step_11397 i)) o
  have hunif : ∀ i, AuxNs2909 (X i) := by
    intro i
    show AuxNs2909 fun o => zmodDef_268 (w.aux_decl_33 1) (q i) (G.auxDef_1363 v h (σ i) o)
    by_cases hi : σ i < h
    · refine aux_lem_32279 (show q i = G.aux_sym_10933 (σ i) from if_pos hi) _ ?_
      have e : (fun o => zmodDef_268 (w.aux_decl_33 1) (G.aux_sym_10933 (σ i)) (G.auxDef_1363 v h (σ i) o)) = G.X (σ i) := by
        funext o
        simp only [AuxNs6046.auxDef_1363, if_pos hi, aux_eq_lem_2846]
      rw [e]
      exact G.aux_lem_17867 (h_step_11397 i)
    · refine aux_lem_32279 (show q i = aux_sym_9275 (σ i) from if_neg hi) _ ?_
      simp only [AuxNs6046.auxDef_1363, if_neg hi]
      exact hU _ (h_step_11397 i)
  have hadm : ∀ i, aux_sym_7570 w sc m (q i) := fun i => by
    show aux_sym_7570 w sc m (ite _ _ _)
    split
    · exact (hA _ (h_step_11397 i)).1
    · exact (hA _ (h_step_11397 i)).2
  have hcard : (Fintype.card (Fin (Finset.range G.n).card) : ℝ) ≤ sc.T := by
    rw [Fintype.card_fin, Finset.card_range]
    have hD : (1 : ℝ) ≤ Fintype.card w.D := by
      haveI := (w.aux_decl_33 1).index_nonempty
      exact_mod_cast Fintype.card_pos
    have h0 : ((G.n : ℝ) + 2) * (Fintype.card w.D : ℝ) ≤ sc.T := hF.card_le
    have aux_sym_1930 : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
    nlinarith
  have key := ℛ.fld_2934 m (fun i => C.aux_sym_8338 (G.n - σ i)) q X (fun _ => 1) hcard
    (fun i => hT _ (Nat.sub_le _ _)) hadm hunif (fun _ => le_rfl)
  have aux_sym_2202 : (aux_sym_4518 Finset.univ fun i => (1 : ℝ≥0) • ℛ.aux_sym_3555 (C.aux_sym_8338 (G.n - σ i)) (q i) (X i)) =
      finsetDef_205 ℛ G C.aux_sym_8338 aux_sym_9275 v h := by
    show _ = aux_sym_4518 (Finset.range G.n) fun j => if j < h then ℛ.aux_sym_3555 (C.aux_sym_8338 (G.n - j)) (G.aux_sym_10933 j) (G.X j)
      else ℛ.aux_sym_3555 (C.aux_sym_8338 (G.n - j)) (aux_sym_9275 j) fun o => zmodDef_268 (w.aux_decl_33 1) (aux_sym_9275 j) (v j o)
    rw [FinsetCardNs14.finset_eq_lem_119 hσ]
    congr 1
    funext i
    simp only [one_smul, Function.comp]
    show ℛ.aux_sym_3555 (C.aux_sym_8338 (G.n - σ i)) (q i) (fun o => zmodDef_268 (w.aux_decl_33 1) (q i) (G.auxDef_1363 v h (σ i) o)) = _
    by_cases hi : σ i < h
    · rw [if_pos hi, aux_eq_lem_16055 ℛ _ (show q i = G.aux_sym_10933 (σ i) from if_pos hi)]
      congr 1
      funext o
      simp only [AuxNs6046.auxDef_1363, if_pos hi, aux_eq_lem_2846]
    · rw [if_neg hi, aux_eq_lem_16055 ℛ _ (show q i = aux_sym_9275 (σ i) from if_neg hi)]
      congr 1
      funext o
      simp only [AuxNs6046.auxDef_1363, if_neg hi]
  rw [← aux_sym_2202]
  refine GaloisNumberFieldNs59.of_alg_hom_nnreal_lem_8 (fun i => G.aux_sym_225 k hk (σ i)) ?_ ?_ ?_ ?_ ?_ key
  · intro i j hij
    exact FinsetCardNs14.injective_of_finset_lem_2 hσ (G.aux_lem_32138 hk (h_step_11397 i).le (h_step_11397 j).le hij)
  · intro i τ
    show C.aux_sym_8338 (G.n - G.optionDef_5 k (G.aux_sym_225 k hk (σ i))) τ = (1 : ℝ≥0) • C.aux_sym_8338 (G.n - σ i) τ
    rw [G.aux_eq_lem_16346 hk (h_step_11397 i).le, one_smul]
  · intro α hα τ
    show C.aux_sym_8338 (G.n - G.optionDef_5 k α) τ = 0
    by_cases hlt : G.optionDef_5 k α < G.n
    · exfalso
      obtain ⟨i, hi⟩ := FinsetCardNs14.eq_of_finset_lem_365 hσ (Finset.mem_range.2 hlt)
      exact hα i (by rw [hi, G.eq_of_option_lem_46 hk α hlt])
    · rw [show G.n - G.optionDef_5 k α = 0 by omega, eq_zero_of_alg_hom_lem_41]
      rfl
  · intro p
    rw [AuxStruct286.aux_eq_lem_8452 hm1 hmn]
    exact (C.S _ _).aux_lem_32991 fun i => C.aux_sym_1246 _ _ i
  · intro i
    rw [G.aux_eq_lem_5450 v hk h1 h2 (h_step_11397 i).le]
    exact (h_step_18435 i).symm

theorem dist_le_of_alg_hom_lem (ℛ : AuxNs205 w sc aux_sym_2847 B) (G : AuxNs6046 (w.aux_decl_33 1) w.aux_sym_9065) {c : ℕ} {g : aux_sym_6503} {p₀ : aux_sym_360 L}
    {cp : FinsetStruct w.toExt} (S : AuxNs2966 w.toAuxStruct6 cp p₀) {aux_sym_5829 : ℕ → (L ≃ₐ[ℚ] L)} {m : ℕ} {ϑ : ℝ}
    (C : AuxNs6553 g m G.n aux_sym_5829 ϑ) (hm1 : 1 ≤ m) (hmn : m ≤ sc.n) (hF : AlgHomLogCardStruct w G c (AuxStruct286.depth sc m) g p₀ aux_sym_5829)
    (hT : ∀ r ≤ G.n, AuxNs5212 w sc aux_sym_2847 B m (C.aux_sym_8338 r)) (aux_sym_9275 : ℕ → ℕ) [∀ j, NeZero (aux_sym_9275 j)] (v : ℕ → aux_sym_1797 → 𝓞 L)
    (hA : ∀ j < G.n, aux_sym_7570 w sc m (G.aux_sym_10933 j) ∧ aux_sym_7570 w sc m (aux_sym_9275 j))
    (hU : ∀ j < G.n, AuxNs2909 fun o => zmodDef_268 (w.aux_decl_33 1) (aux_sym_9275 j) (v j o))
    (hiv : ∀ j < G.n, (fun o => aux_sym_1850 (w.aux_decl_33 1) (zmodDef_268 (w.aux_decl_33 1) (aux_sym_9275 j) (v j o))) = v j)
    (h_step_14993 : ∀ k < G.n, ∀ x x' : w.W.M.F,
      w.AuxNs6522 (AuxStruct286.depth sc m) (algHomNnrealOptionDef G C k) (G.optionDef_64 v k (w.algHomDef_175 1 (G.X k))) x →
      w.AuxNs6522 (AuxStruct286.depth sc m) (algHomNnrealOptionDef G C k) (G.optionDef_64 v k (v k)) x' →
      dist (S.aux_sym_344 (g.β.toNNReal • x')) (S.aux_sym_344 (g.β.toNNReal • x)) ≤ g.β / sc.T) :
    dist (S.aux_sym_344 (g.β.toNNReal • finsetDef_205 ℛ G C.aux_sym_8338 aux_sym_9275 v 0)) (S.aux_sym_344 (g.β.toNNReal • finsetDef_205 ℛ G C.aux_sym_8338 aux_sym_9275 v G.n)) ≤
      G.n * g.β / sc.T := by
  rw [mul_div_assoc]
  refine dist_le_of_nnreal_lem_16 S g.β.toNNReal ℛ G C.aux_sym_8338 aux_sym_9275 v (g.β / sc.T) fun k hk => ?_
  have hx := of_alg_hom_lem_142 ℛ G C hm1 hmn hF hT aux_sym_9275 v hA hU hiv hk (Nat.le_succ k) le_rfl
  have hx' := of_alg_hom_lem_142 ℛ G C hm1 hmn hF hT aux_sym_9275 v hA hU hiv hk le_rfl (Nat.le_succ k)
  have e1 : G.auxDef_1363 v (k + 1) k = w.algHomDef_175 1 (G.X k) := by
    simp only [AuxNs6046.auxDef_1363, if_pos (Nat.lt_succ_self k)]
  have e2 : G.auxDef_1363 v k k = v k := by simp only [AuxNs6046.auxDef_1363, lt_irrefl, if_false]
  rw [e1] at hx
  rw [e2] at hx'
  rw [dist_comm]
  exact h_step_14993 k hk _ _ hx hx'

end aux_sym_10207.AuxNs316.AuxNs4043

namespace aux_sym_10207.AuxNs316.AuxNs4043
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_10207.AuxNs316

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_eq_zero_of_alg_hom_lem_2 (c : ℕ) (w : AuxNs1686 L) (cp : FinsetStruct w.toExt) (p₀ : aux_sym_360 L)
    (S : AuxNs2966 w.toAuxStruct6 cp p₀) (sc : AuxStruct286) (g : aux_sym_6503) (aux_sym_5829 : ℕ → (L ≃ₐ[ℚ] L)) (G : AuxNs6046 (w.aux_decl_33 1) w.aux_sym_9065) (m : ℕ)
    (C : AuxNs6553 g m G.n aux_sym_5829 (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (aux_sym_2847 : ℕ) (B : ℝ) (ℛ : AuxNs205 w sc aux_sym_2847 B) :
    1 ≤ m → m ≤ sc.n → AlgHomLogCardStruct w G c (AuxStruct286.depth sc m) g p₀ aux_sym_5829 → (∀ r ≤ G.n, AuxNs5212 w sc aux_sym_2847 B m (C.aux_sym_8338 r)) →
    (∀ k < G.n, aux_sym_7570 w sc m (G.aux_sym_10933 k) ∧ aux_sym_7570 w sc m (G.M k)) →
    ((∀ k < G.n, ∀ x x' : w.W.M.F, w.AuxNs6522 (AuxStruct286.depth sc m) (algHomNnrealOptionDef G C k) (G.optionDef_64 G.aux_sym_7269 k (w.algHomDef_175 1 (G.X k))) x →
        w.AuxNs6522 (AuxStruct286.depth sc m) (algHomNnrealOptionDef G C k) (G.optionDef_64 G.aux_sym_7269 k (G.aux_sym_7269 k)) x' →
        dist (S.aux_sym_344 (g.β.toNNReal • x')) (S.aux_sym_344 (g.β.toNNReal • x)) ≤ g.β / sc.T) →
      dist (S.aux_sym_344 (g.β.toNNReal • finsetDef_392 ℛ G C.aux_sym_8338)) (S.aux_sym_344 (g.β.toNNReal • finsetDef_332 ℛ G C.aux_sym_8338)) ≤
        G.n * g.β / sc.T) ∧
    ∀ aux_sym_9292 : aux_sym_1797 → aux_sym_8728 w.D (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ)), (aux_sym_9292 = G.R ∨ ∃ j < G.N, aux_sym_9292 = G.aux_sym_491 j) →
    ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
    (∀ k < G.n, ∀ x x' : w.W.M.F, w.AuxNs6522 (AuxStruct286.depth sc m) (algHomNnrealOptionDef G C k) (G.optionDef_64 (auxDef_1562 w G c' aux_sym_9292) k (w.algHomDef_175 1 (G.X k))) x →
        w.AuxNs6522 (AuxStruct286.depth sc m) (algHomNnrealOptionDef G C k) (G.optionDef_64 (auxDef_1562 w G c' aux_sym_9292) k ((auxDef_1562 w G c' aux_sym_9292) k)) x' →
        dist (S.aux_sym_344 (g.β.toNNReal • x')) (S.aux_sym_344 (g.β.toNNReal • x)) ≤ g.β / sc.T) →
      dist (S.aux_sym_344 (g.β.toNNReal • finsetDef_205 ℛ G C.aux_sym_8338 G.aux_sym_10933 (G.small (auxDef_9061 w c' aux_sym_9292)) 0))
          (S.aux_sym_344 (g.β.toNNReal • finsetDef_332 ℛ G C.aux_sym_8338)) ≤ G.n * g.β / sc.T := by
  intro hm1 hmn hF hT hA
  refine ⟨fun h_step_14993 => ?_, fun aux_sym_9292 h_step_37551 c' hc' h_step_14993 => ?_⟩
  · rw [← aux_eq_lem_728 ℛ G C.aux_sym_8338, ← aux_eq_lem_8389 ℛ G C.aux_sym_8338 G.M G.aux_sym_7269]
    exact dist_le_of_alg_hom_lem ℛ G S C hm1 hmn hF hT G.M G.aux_sym_7269 hA (fun j hj => G.aux_lem_26744 hj.le)
      (fun j hj => G.aux_eq_lem_1288 hj.le) h_step_14993
  · have e : ∀ j < G.n, auxDef_1562 w G c' aux_sym_9292 j = G.small (auxDef_9061 w c' aux_sym_9292) j := fun j hj => by
      unfold auxDef_1562
      rw [if_neg hj.ne]
    rw [aux_eq_lem_7891 ℛ G C.aux_sym_8338 G.aux_sym_10933 (fun j hj => (e j hj).symm) 0, ← aux_eq_lem_8389 ℛ G C.aux_sym_8338 G.aux_sym_10933 (auxDef_1562 w G c' aux_sym_9292)]
    refine dist_le_of_alg_hom_lem ℛ G S C hm1 hmn hF hT G.aux_sym_10933 (auxDef_1562 w G c' aux_sym_9292) (fun j hj => ⟨(hA j hj).1, (hA j hj).1⟩)
      (fun j hj => ?_) (fun j hj => ?_) h_step_14993
    · rw [e j hj]
      exact (aux_iff_lem_1763.1 (AuxNs6126.aux_lem_10571 w G aux_sym_9292 h_step_37551 c')).1 ⟨j, hj⟩
    · rw [e j hj]
      exact aux_eq_lem_1917 G (auxDef_9061 w c' aux_sym_9292) hj

end aux_sym_10207.AuxNs316.AuxNs4043
