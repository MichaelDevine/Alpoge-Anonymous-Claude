import Proofs.IntermediateField.IntermediateFieldMatrixDetDefs
import Proofs.IntermediateField.IntermediateFieldMatrixDet12

noncomputable section

namespace aux_sym_5167.aux_sym_7037.AuxNs5350

open Module AuxNs6291 IntermediateField AuxNs5946 AuxNs6225 AuxNs6225.AuxStruct29 AuxNs6225.AuxNs96 MvPolynomial
open scoped Classical

section
variable {P : Type} [AuxNs32 P] {S : P → AuxNs38} {n : P → ℕ}

theorem aux_lem_5698 (aux_sym_9502 : aux_decl_471) (wl : aux_decl_592) (hS : AuxNs5212 S) (hn : AuxNs5212 n) :
    auxDef_1431 ((AuxStruct121.aux_sym_363 P).aux_sym_373 fun π => aux_sym_311 (S π) (n π) ⊕ AuxStruct7 (S π)) fun _ x C =>
      aux_sym_7508 (x.2 ∘ .inl) (x.2 ∘ .inr) C.z := fun _ ρ _ hC =>
  have h := (aux_sym_9502.defs.var (Γ := .aux_sym_363 P) fun π => aux_sym_311 (S π) (n π) ⊕ AuxStruct7 (S π)).pull ρ
  aux_lem_22827 aux_sym_9502 wl hC (hS.comp ρ.aux_sym_939) (hn.comp ρ.aux_sym_939) (.intro fun _ ρ' j => (h.aux_lem_373 ρ' fun π => .inl (j π) :))
    (.intro fun _ ρ' j => (h.aux_lem_373 ρ' fun π => .inr (j π) :))

theorem of_mvpoly_lem_387 (aux_sym_9502 : aux_decl_471) (wl : aux_decl_592) (hS : AuxNs5212 S) (hn : AuxNs5212 n) {n' a : P → ℕ} (hn' : AuxNs5212 n') (ha : AuxNs5212 a)
    (p : ∀ π, Fin (n' π) → MvPolynomial (Fin (S π).s) ℤ) (hp : ∀ π j, aux_sym_5460 (p π j) ≤ a π) :
    complexDef_57 (fun π => aux_sym_311 (S π) (n π) ⊕ AuxStruct7 (S π)) fun π => AuxNs297 (p π) := by
  have h := aux_sym_9502.defs.var (Γ := .aux_sym_363 P) fun π => aux_sym_311 (S π) (n π) ⊕ AuxStruct7 (S π)
  have hc : AuxNs3301 ((AuxStruct121.aux_sym_363 P).aux_sym_373 fun π => aux_sym_311 (S π) (n π) ⊕ AuxStruct7 (S π)) (fun π => aux_sym_311 (S π) (n π))
      fun _ x => x.2 ∘ .inl := .intro fun _ ρ j => (h.aux_lem_373 ρ fun π => .inl (j π) :)
  have h1 := wl.aux_sym_3390 (Γ := (AuxStruct121.aux_sym_363 P).aux_sym_373 fun π => aux_sym_311 (S π) (n π) ⊕ AuxStruct7 (S π)) p (aux_decl_453 hS).s (aux_decl_453 hS).r hn'
    ha hp (aux_lem_25500 hc) (aux_lem_7510 hc)
  have h2 := aux_sym_9502.cur.ex (Γ := (AuxStruct121.aux_sym_363 P).aux_sym_373 fun π => aux_sym_311 (S π) (n π) ⊕ AuxStruct7 (S π)) ((AuxNs5212.const 2).mul hn)
    (aux_lem_5698 aux_sym_9502 wl hS hn)
  exact aux_sym_9502.defs.and h1 h2

end

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

theorem aux_injective_lem_365 : Function.Injective (box (n := n)) := fun _ _ h =>
  Prod.ext (Fin.ext (DFunLike.congr_fun h 0)) (Fin.ext (DFunLike.congr_fun h 1))

theorem aeval_sum_eq_lem_9 (a : Fin (n + 1) × Fin (n + 1) → k) (z : Fin 2 → K) :
    aeval z (∑ t, monomial (box t) (a t)) = ∑ t, a t • (z 0 ^ (t.1 : ℕ) * z 1 ^ (t.2 : ℕ)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, Algebra.smul_def]
  rfl

theorem mvpoly_coeff_eq_lem_2 (a : Fin (n + 1) × Fin (n + 1) → k) (t) :
    (∑ t, monomial (box t) (a t) : MvPolynomial (Fin 2) k).coeff (box t) = a t := by
  simp [coeff_monomial, aux_injective_lem_365.eq_iff]

theorem coeff_of_mvpoly_lem_24 {z : Fin 2 → K} {G : MvPolynomial (Fin 2) k} (h : AuxNs2369.AuxNs3650 n z G) :
    AuxNs400 (fun t : Fin (n + 1) × Fin (n + 1) => G.coeff (box t)) z := by
  have e : G = ∑ t : Fin (n + 1) × Fin (n + 1), monomial (box t) (G.coeff (box t)) := by
    ext μ
    by_cases hμ : ∃ t : Fin (n + 1) × Fin (n + 1), box t = μ
    · obtain ⟨t, rfl⟩ := hμ
      rw [mvpoly_coeff_eq_lem_2]
    · have h0 : G.coeff μ = 0 := by
        by_contra h0
        have h1 (j) : μ j ≤ n := (monomial_le_degreeOf j (mem_support_iff.mpr h0)).trans
          ((degreeOf_le_totalDegree G j).trans h.2.2.2)
        exact hμ (aux_eq_lem_11249 μ (h1 0) (h1 1))
      push Not at hμ
      simp [h0, coeff_monomial, hμ]
  refine ⟨fun h0 => h.2.1 ?_, ?_⟩
  · rw [e]
    exact Finset.sum_eq_zero fun t _ => by rw [show G.coeff (box t) = 0 from congrFun h0 t, map_zero]
  · rw [← aeval_sum_eq_lem_9, ← e]
    exact h.2.2.1

variable {S : AuxNs38}

theorem aux_lem_6270 [AuxNs699 k K] (aux_sym_741 : AuxNs339) (c : aux_sym_311 S n → k) {z : Fin 2 → K} {X : Frame k K}
    {e : ∀ w, Fin (dim S.g w) → K} (hf : AuxNs177 S.g S.n₀ S.n₁ S.L S.L z X (aux_sym_8060 c) e) : {t | Core c X e t}.Countable := by
  rcases Set.eq_empty_or_nonempty {t | Core c X e t} with h | ⟨_, f, Q, o, -⟩
  · rw [h]
    exact Set.countable_empty
  obtain ⟨Z, aux_sym_5944⟩ := aux_sym_741 k K S.g S.n₀ S.n₁ S.m S.s S.r S.L S.L S.L' S.L₁ z X _ e (auxDef_1581 c) hf o.low.2.2.2 o.aux_sym_3124.2.1
    o.aux_sym_3124.2.2 _ _ o.basis.1 o.basis.2
  let T := Subfield.closure ((Z : Set k) ∪ Set.range c)
  have hT : (T : Set k).Countable := Cardinal.le_aleph0_iff_set_countable.mp
    ((Subfield.cardinalMk_closure_le_max _).trans (max_le (Cardinal.le_aleph0_iff_set_countable.mpr
      (Z.countable_toSet.union (Set.countable_range c))) le_rfl))
  have hc (i) : c i ∈ T := Subfield.subset_closure (.inr ⟨i, rfl⟩)
  refine (Set.countable_pi fun _ : AuxStruct7 S => hT).mono ?_
  rintro _ ⟨f', Q', o', rfl⟩ i
  refine aux_sym_4821 (aux_sym_5944 T (fun a ha => Subfield.subset_closure (.inl ha)) S.A _ (aux_sym_7737 c) S.M S.M' S.M₁ S.σ S.σ' S.σ₁
    _ _ _ _ _ (fun _ => hc _) (fun ν w i j => ?_) (aux_sym_10990 c X e f' Q') rfl o').1 i
  unfold aux_sym_7737
  split_ifs
  exacts [hc _, T.zero_mem]

theorem aux_lem_17653 [AuxNs699 k K] (aux_sym_741 : AuxNs339) (aux_sym_4077 : AuxNs324) (c : aux_sym_311 S n → k) (z : Fin 2 → K) :
    {t | aux_sym_7508 c t z}.Countable := by
  obtain ⟨h1, h2⟩ := aux_sym_4077 k K z S.g S.n₀ S.n₁ S.L S.s
  refine (h1.biUnion fun X _ => ((h2 X).2 (aux_sym_8060 c)).biUnion (t := fun f _ => {t | Core c X (aux_sym_84 f) t}) ?_).mono ?_
  · rintro _ ⟨e, hf, rfl⟩
    rw [aux_eq_lem_12404]
    exact aux_lem_6270 aux_sym_741 c hf
  · rintro t ⟨-, X, e, hf, ht⟩
    obtain ⟨j, l, l', -, -, hx⟩ := hf.x
    refine Set.mem_iUnion₂.mpr ⟨X, ⟨j, l, l', hx⟩, Set.mem_iUnion₂.mpr ⟨_, ⟨e, hf, rfl⟩, ?_⟩⟩
    rwa [aux_eq_lem_12404]

theorem aux_decl_403 (aux_sym_9502 : aux_decl_471) (wl : aux_decl_592) (aux_sym_741 : AuxNs339) (aux_sym_4077 : AuxNs324) {n' : ℕ} (p : Fin n' → MvPolynomial (Fin S.s) ℤ) :
    AuxNs397 Sum.inl (AuxNs297 (n := n) p) := by
  intro c
  by_cases h0 : (fun i => c (.inl i)) = 0
  · refine Set.countable_empty.mono ?_
    rintro y ⟨⟨-, C, -, h, -⟩, rfl⟩
    exact h.1 h0
  obtain ⟨m, T, hT⟩ := aux_sym_9502.cur.list (∑ t, monomial (box t) (c (.inl t))) fun h => h0 (funext fun t => by
    have := mvpoly_coeff_eq_lem_2 (fun i => c (.inl i)) t
    rw [h] at this
    exact this.symm)
  refine (Set.countable_iUnion fun i => (aux_lem_17653 aux_sym_741 aux_sym_4077 c (T i).z).image (Sum.elim c)).mono ?_
  rintro y ⟨⟨-, C, -, h⟩, rfl⟩
  obtain ⟨i, hi⟩ := hT C ((aeval_sum_eq_lem_9 _ _).trans h.1.2)
  exact Set.mem_iUnion.mpr ⟨i, y ∘ .inr, (hi _ _ (aux_lem_5698 (P := Unit) aux_sym_9502 wl (.const S) (.const n)) () (⟨⟩, y)).mp h,
    Sum.elim_comp_inl_inr y⟩

end

theorem ring_hom_complex_exists_of_mvpoly_lem (li : Lift) (aux_sym_9054 : AuxNs450) (aux_sym_6762 : eventuallyDef_10) (ta : AuxNs332) {S : AuxNs38} {n n' : ℕ} {K : Type} [Field K]
    [Algebra aux_sym_7787 K] [AuxNs699 aux_sym_7787 K] {p : Fin n' → MvPolynomial (Fin S.s) ℤ} {c : aux_sym_311 S n → aux_sym_7787} {t : AuxStruct7 S → aux_sym_7787}
    {z : Fin 2 → K} (hz : adjoin aux_sym_7787 (Set.range z) = ⊤) (ht : mvpolyLinIndepAevalDef p (aux_sym_8060 c) (auxDef_1581 c)) (h : aux_sym_7508 c t z) :
    ∃ σ : aux_sym_7787 →+* ℂ, AuxNs297 p (σ ∘ Sum.elim c t) := by
  obtain ⟨hm, X, e, hf, f, Q, o, rfl⟩ := h
  obtain ⟨σ, C, j, X', sp, h1, h2, hl, hs, h3, -⟩ := li K z X hz
  obtain ⟨h4, h5⟩ := h3 n _ hm
  have aux_sym_10106 := aux_sym_9054 Unit _ aux_sym_7787 K ℂ _ _ _ hl X (fun _ => X') _ (.of_forall fun _ => h2) hs _ _ _ _ _ z _ _ e hf
  have h7 := aux_sym_6762 Unit _ aux_sym_7787 K ℂ _ _ _ hl X (fun _ => X') _ (.of_forall fun _ => h2) hs S _ rfl o
  have h_step_21241 := (ta aux_sym_7787 _ _ _ p (aux_sym_8060 c) (auxDef_1581 c)).2 Unit ℂ _ _ hl.const
  obtain ⟨_, aux_sym_10106, ⟨h7, h_step_21577⟩, h_step_21241⟩ := (aux_sym_10106.and (h7.and h_step_21241)).exists
  have h_step_256 : (aux_sym_10990 c X e f Q).push X' σ j sp = aux_sym_10990 (σ ∘ c) X' (fun w i => j (e w i)) (j ∘ f) (sp ∘ Q) := by
    unfold aux_sym_10990 aux_sym_2482.push
    congr 1
    funext ν w i
    obtain ⟨_, h⟩ := (AuxNs6770.aux_sym_113 hl (aux_sym_7737 c ν w i) (e w)).exists
    refine h.trans (Finset.sum_congr rfl fun l _ => ?_)
    unfold aux_sym_7737
    split_ifs <;> simp
  rw [h_step_256] at h7 h_step_21577
  refine ⟨σ, h_step_21241.mpr ht, C, h5, h4, X', fun w i => j (e w i), h1 ▸ aux_sym_10106, j ∘ f, sp ∘ Q, h7, ?_⟩
  exact ((congrArg aux_sym_271 h_step_21577).trans (aux_eq_lem_9564 _ _)).symm

theorem aux_decl_447 (sp : AuxNs96.AuxNs263) (en : auxDef_12389) (no : AuxNs285) : auxDef_11112 fun k _ _ _ _ g n₀ n₁ m s r L L' L₁ X b e u =>
    ∀ (A : ℕ) (q : Fin g → k) (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) k),
    (∀ ν, q ν ≠ 0 ∧ ∀ w ∈ aux_decl_303 n₀ n₁, (c ν w).det ≠ 0) → ∃ M ≤ s * s * (L + 1) * aux_sym_377 X,
      ∃ M' ≤ s * s * (L' + 1) * aux_sym_377 X, ∃ M₁ ≤ s * s * (L₁ + 1) * aux_sym_377 X, ∃ σ σ' σ₁ f f₁ Q Q' Q₁,
        aux_sym_2482.aux_sym_7050 (S := ⟨g, n₀, n₁, A, m, s, r, M, M', M₁, L, L', L₁, σ, σ', σ₁⟩)
          ⟨X, b, u, q, fun ν w i => ∑ j, c ν w i j • e w j, f, f₁, Q, Q', Q₁⟩ := by
  intro k K _ _ _ _ g n₀ n₁ m s r N L L' L₁ z X b e u hf hm hL' hL₁ A q c hc
  obtain ⟨M, hM, Q, hQ⟩ := en k K X s b hf.branch L
  obtain ⟨M', hM', Q', hQ'⟩ := en k K X s b hf.branch L'
  obtain ⟨M₁, hM₁, Q₁, hQ₁⟩ := en k K X s b hf.branch L₁
  obtain ⟨⟨f₁, h₁⟩, h⟩ := aux_lem_44 sp X hf.aux_sym_2928 hf.low.1
  obtain ⟨f, h⟩ := h m hm
  obtain ⟨σ', f', a1, a2⟩ := (no k K X s b hf.branch L' m M' Q' _ f (by omega) hL' hQ' (AuxNs146.aux_sym_208 h) h).1
  obtain ⟨σ₁, f₁', aux_sym_8407, aux_sym_6691⟩ := (no k K X s b hf.branch L₁ 1 M₁ Q₁ _ f₁ one_pos hL₁ hQ₁ (AuxNs146.aux_sym_208 h₁) h₁).1
  have hw := (aux_lem_21222 n₀ n₁).2.2.2.2
  have aux_sym_6544 (f : Fin (dim g (2 * n₀ + n₁ + 1)) → K) (h : AuxNs146 X _ f) :=
    no k K X s b hf.branch L _ M Q _ f (Nat.succ_pos _) hf.aux_sym_3124.1 hQ (AuxNs146.aux_sym_208 h) h
  obtain ⟨σ, e', c1, c2⟩ := (aux_sym_6544 _ (hf.basis _ hw).1).1
  have hb (ν w) (hw : w ∈ aux_decl_303 n₀ n₁) := AuxNs146.mul (hf.basis w hw).1 ((hc ν).2 w hw)
  exact ⟨M, hM, M', hM', M₁, hM₁, σ, σ', σ₁, f', f₁', Q, Q', Q₁, ⟨hf.low.1, hf.low.2.1, hf.low.2.2, hm⟩, hf.aux_sym_2928,
    hf.branch, ⟨hQ, hQ', hQ₁⟩, ⟨hf.aux_sym_3124.1, hL', hL₁⟩, fun ν => ⟨(hc ν).1, ((aux_sym_6544 _ (hb ν _ hw)).2 σ e' c1 c2).1, hb ν⟩,
    ⟨a1, aux_sym_8407⟩, a2, aux_sym_6691⟩

end aux_sym_5167.aux_sym_7037.AuxNs5350
