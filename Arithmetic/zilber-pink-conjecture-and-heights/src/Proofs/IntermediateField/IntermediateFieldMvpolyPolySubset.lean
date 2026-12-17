import Proofs.IntermediateField.IntermediateFieldMvpolySubgroup
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix29
import Proofs.MvPolynomial.MvpolySubmoduleLe2

set_option autoImplicit false
noncomputable section
namespace aux_sym_3620.Y
open aux_sym_9078 Matrix MvPolynomial aux_sym_5125
variable {g : ℕ} {𝓕 : Set (aux_sym_3628 g → ℂ)} {Γ : Subgroup (aux_sym_5458 g)} {S V W W' : Set (aux_sym_3628 g)}

theorem aux_sym_60 (h : aux_sym_223 𝓕 W) : W ⊆ aux_sym_5808 g := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun _ h => h.1

theorem aux_decl_379 (h : auxDef_3 𝓕 Γ) (W) : BddAbove (aux_decl_20 𝓕 W) :=
  h.2.2.1.bddAbove.mono (by rintro _ ⟨c, h1, h2⟩; exact ⟨c, h1, fun i => ⟨(h2 i).1, aux_sym_60 (h2 i).1.1⟩⟩)

theorem aux_le_lem_110 (h : auxDef_3 𝓕 Γ) (s : W ⊆ W') : dim 𝓕 W ≤ dim 𝓕 W' :=
  csSup_le_csSup' (aux_decl_379 h _) fun _ ⟨c, h1, h2⟩ => ⟨c, h1, fun i => ⟨(h2 i).1, (h2 i).2.trans s⟩⟩

theorem aux_sym_5685 (h : auxDef_3 𝓕 Γ) (a : auxDef_14139 𝓕 W) (b : auxDef_14139 𝓕 W') (s : W ⊂ W') :
    dim 𝓕 W < dim 𝓕 W' := by
  obtain ⟨c, h1, h2⟩ := Nat.sSup_mem (s := aux_decl_20 𝓕 W)
    ⟨0, fun _ => W, Subsingleton.strictMono (α := Fin 1) _, fun _ => ⟨a, subset_rfl⟩⟩ (aux_decl_379 h W)
  unfold dim
  generalize sSup (aux_decl_20 𝓕 W) = n at c h1 h2
  refine le_csSup (aux_decl_379 h W') ⟨Fin.snoc c W', Fin.strictMono_iff_lt_succ.2 fun i => ?_, fun i => ?_⟩
  · refine i.lastCases ?_ fun j => ?_
    · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
      exact (h2 _).2.trans_ssubset s
    · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
      exact h1 Fin.castSucc_lt_succ
  · refine i.lastCases ?_ fun j => ?_
    · rw [Fin.snoc_last]; exact ⟨b, subset_rfl⟩
    · rw [Fin.snoc_castSucc]; exact ⟨(h2 j).1, (h2 j).2.trans s.subset⟩

theorem aux_subset_lem_120 (h : auxDef_3 𝓕 Γ) {P : Set (aux_sym_3628 g) → Prop} (hP : ∀ Y, P Y → auxDef_14139 𝓕 Y) (a : P W) :
    ∃ W', W ⊆ W' ∧ Maximal P W' := by
  have b : BddAbove (dim 𝓕 '' {Y | P Y ∧ W ⊆ Y}) :=
    ⟨_, Set.forall_mem_image.2 fun Y hY => aux_le_lem_110 h (aux_sym_60 (hP Y hY.1).1)⟩
  obtain ⟨Y, h1, h2⟩ := Nat.sSup_mem (Set.Nonempty.image _ (by exact ⟨W, a, subset_rfl⟩)) b
  exact ⟨Y, h1.2, h1.1, fun Y' p s => by_contra fun n => (aux_sym_5685 h (hP _ h1.1) (hP _ p) ⟨s, n⟩).not_ge
    (h2 ▸ le_csSup b ⟨Y', ⟨p, h1.2.trans s⟩, rfl⟩)⟩

theorem aux_sym_324 (τ : aux_sym_3628 g) : aux_sym_47 (1 : AuxNs196 g ℤ) τ = τ := by
  rw [aux_sym_47, den, Matrix.map_one _ Int.cast_zero Int.cast_one, ← fromBlocks_one, toBlocks_fromBlocks₁₁,
    toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  simp

theorem aux_eq_lem_16479 (h : auxDef_3 (aux_sym_4531 Γ) Γ) (c : aux_sym_223 (aux_sym_4531 Γ) W) {τ} (hτ : τ ∈ W) :
    {τ' | ∃ γ ∈ Γ, τ' = aux_sym_47 γ.1 τ} ⊆ W := fun τ' h' => by
  obtain ⟨T, t, rfl⟩ := c
  refine ⟨aux_sym_60 (h.1 τ hτ.1).1 h', fun f hf => ?_⟩
  obtain ⟨γ, hγ, rfl⟩ := h'
  obtain ⟨k, hk⟩ := t hf
  rw [hk.inv γ hγ τ hτ.1, hτ.2 f hf, mul_zero]

theorem aux_lem_241 (h : auxDef_3 (aux_sym_4531 Γ) Γ) (hV : auxDef_14139 (aux_sym_4531 Γ) V) (l : IsLeast {S | AuxNs5216 Γ S ∧ V ⊆ S} S) {T τ}
    (t : AuxNs5216 Γ T) (d : dim (aux_sym_4531 Γ) V + dim (aux_sym_4531 Γ) T < dim (aux_sym_4531 Γ) S) (hτ : τ ∈ V ∩ T) :
    ∃ W, auxDef_1201 (aux_sym_4531 Γ) Γ V W ∧ τ ∈ W ∧ dim (aux_sym_4531 Γ) W < dim (aux_sym_4531 Γ) V := by
  obtain ⟨W, aux_sym_3055, ⟨a, b, c⟩, aux_sym_2416⟩ := aux_subset_lem_120 h (P := fun Y => auxDef_14139 (aux_sym_4531 Γ) Y ∧ Y ⊆ V ∧
    aux_sym_3781 (aux_sym_4531 Γ) Γ Y ≤ dim (aux_sym_4531 Γ) T) (fun _ p => p.1) ⟨h.1 τ (aux_sym_60 hV.1 hτ.1), aux_eq_lem_16479 h hV.1 hτ.1, by
      have := Nat.sInf_le (s := {n | ∃ S, AuxNs5216 Γ S ∧ {τ' | ∃ γ ∈ Γ, τ' = aux_sym_47 γ.1 τ} ⊆ S ∧ dim (aux_sym_4531 Γ) S = n})
        ⟨T, t, aux_eq_lem_16479 h (h.2.1 T t).1 hτ.2, rfl⟩
      simp only [aux_sym_3781]
      omega⟩
  refine ⟨W, ⟨a, b, fun Y y s1 s2 => not_le.1 fun n => s1.2 (aux_sym_2416 ⟨y, s2, n.trans c⟩ s1.1)⟩, aux_sym_3055 ⟨1, Γ.one_mem, (aux_sym_324 τ).symm⟩,
    aux_sym_5685 h a hV ⟨b, fun e => ?_⟩⟩
  obtain rfl := b.antisymm e
  obtain ⟨S', a', b', k⟩ := Nat.sInf_mem (s := {n | ∃ S, AuxNs5216 Γ S ∧ W ⊆ S ∧ dim (aux_sym_4531 Γ) S = n}) ⟨_, S, l.1.1, l.1.2, rfl⟩
  have := aux_le_lem_110 h (l.2 ⟨a', b'⟩)
  simp only [aux_sym_3781] at c
  omega

theorem eval_eq_of_complex_lem {ι : Type} {P : MvPolynomial ι ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (c : ℂ) (x : ι → ℂ) :
    eval (fun i => c * x i) P = c ^ k * eval x P := by
  simp only [eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h : ∑ i ∈ d.support, d i = k := by
    show d.degree = k
    rw [Finsupp.degree_eq_weight_one]; exact hP (mem_support_iff.1 hd)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h]
  ring
theorem eval_eq_of_mvpoly_complex_lem_13 {r k : ℕ} {P : MvPolynomial (Fin (r + 1)) ℂ} (hP : P.IsHomogeneous k) {x : Fin (r + 1) → ℂ} (h : x 0 ≠ 0) :
    eval x P = x 0 ^ k * eval (Fin.cons 1 fun i => x i.succ / x 0) P := by
  rw [← eval_eq_of_complex_lem hP]
  congr 2
  funext i
  refine i.cases (by simp) fun i => ?_
  rw [Fin.cons_succ, mul_div_cancel₀ _ h]
theorem aux_sym_8476 {r k : ℕ} {P : MvPolynomial (Fin (r + 1)) ℂ} (hP : P.IsHomogeneous k)
    (h : ∀ x : Fin r → ℂ, eval (Fin.cons 1 x) P = 0) : P = 0 := by
  refine (mul_eq_zero.1 (MvPolynomial.funext (p := X 0 * P) (q := 0) fun x => ?_)).resolve_left (X_ne_zero _)
  by_cases h0 : x 0 = 0
  · simp [h0]
  · rw [map_mul, eval_eq_of_mvpoly_complex_lem_13 hP h0, h, mul_zero, mul_zero, map_zero]
theorem of_mvpoly_subfield_lem_2 (K : Subfield ℂ) {e : ℕ} {P : MvPolynomial (Fin 2) ℂ} (h0 : P ≠ 0) (hP : AuxNs781 K e P) {x : Fin 2 → ℂ}
    (hx : x 0 ≠ 0) (h : eval x P = 0) : AuxNs317.AuxStruct27 K e {x 1 / x 0} := by
  obtain ⟨⟨k, ke, hk⟩, hc⟩ := hP
  let p : Polynomial K := ∑ m ∈ P.support, Polynomial.monomial (m 1) ⟨P.coeff m, hc m⟩
  have ev : ∀ y : Fin 1 → ℂ, Polynomial.aeval (y 0) p = eval (Fin.cons 1 y) P := fun y => by
    simp only [p, map_sum, Polynomial.aeval_monomial, eval_eq']
    refine Finset.sum_congr rfl fun m _ => congrArg _ (Eq.trans ?_ (Fin.prod_univ_two _).symm)
    exact ((congrArg (· * _) (one_pow _)).trans (one_mul _)).symm
  have p0 : p ≠ 0 := fun e => h0 (aux_sym_8476 hk fun y => by rw [← ev, e, map_zero])
  have p1 : Polynomial.aeval (x 1 / x 0) p = 0 := (ev fun i => x i.succ / x 0).trans
    ((mul_eq_zero.1 ((eval_eq_of_mvpoly_complex_lem_13 hk hx).symm.trans h)).resolve_left (pow_ne_zero _ hx))
  have hi : IsIntegral K (x 1 / x 0) := IsAlgebraic.isIntegral ⟨p, p0, p1⟩
  refine ⟨_, IntermediateField.adjoin.finiteDimensional hi, ?_, IntermediateField.subset_adjoin _ _⟩
  rw [IntermediateField.adjoin.finrank hi]
  refine (Polynomial.natDegree_le_of_dvd (minpoly.dvd K _ p1) p0).trans (Polynomial.natDegree_sum_le_of_forall_le _ _
    fun m hm => (Polynomial.natDegree_monomial_le _).trans ?_)
  exact ((Finsupp.le_degree 1 m).trans (le_totalDegree hm)).trans (hk.totalDegree_le.trans ke)
theorem card_of_subfield_complex_lem (K : Subfield ℂ) {ι : Type} (s : Finset ι) (x : ι → ℂ) {n : ℕ} (h : ∀ i, AuxNs317.AuxStruct27 K n {x i}) :
    AuxNs317.AuxStruct27 K (n ^ s.card) (x '' s) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊥, inferInstance, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨L, _, l1, aux_sym_1247⟩ := ih
    obtain ⟨L', _, aux_sym_2187, aux_sym_3490⟩ := h a
    refine ⟨L ⊔ L', inferInstance, (IntermediateField.finrank_sup_le L L').trans ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem ha, pow_succ]; exact Nat.mul_le_mul l1 aux_sym_2187
    · rw [Finset.coe_insert, Set.image_insert_eq]
      exact Set.insert_subset ((le_sup_right : L' ≤ _) (aux_sym_3490 rfl)) fun y hy => (le_sup_left : L ≤ _) (aux_sym_1247 hy)
theorem coeff_mem_of_mvpoly_subfield_lem_2 (K : Subfield ℂ) {ι ι' : Type} (f : ι → ι') {P : MvPolynomial ι ℂ} (h : ∀ m, P.coeff m ∈ K) (m) :
    (rename f P).coeff m ∈ K := by
  classical
  rw [P.as_sum, map_sum, coeff_sum]
  refine sum_mem fun d _ => ?_
  rw [rename_monomial, coeff_monomial]
  split_ifs
  exacts [h d, zero_mem K]

variable {K : IntermediateField ℚ ℂ} {M : ℕ} {ω ω' : ℝ} {𝒯 : Finset (Finset (aux_sym_6119 g M))}

theorem aux_lem_12604 (h : auxDef_3 (aux_sym_4531 Γ) Γ) (f : AuxNs1384 Γ K M ω ω' V) : auxDef_5437 Γ K M ω ω' V := by
  have o : {Q | Maximal (fun Y => AuxNs5216 Γ Y ∧ Y ⊆ V) Q} ⊆ {W | auxDef_1201 (aux_sym_4531 Γ) Γ V W} := fun Q hQ => by
    refine ⟨h.2.1 Q hQ.1.1, hQ.1.2, fun W w s1 s2 => ?_⟩
    have aux_sym_5336 := Nat.sInf_le (s := {n | ∃ S, AuxNs5216 Γ S ∧ Q ⊆ S ∧ dim (aux_sym_4531 Γ) S = n})
      ⟨Q, hQ.1.1, subset_rfl, rfl⟩
    obtain ⟨S₀, l, -⟩ := h.2.2.2 W w
    obtain ⟨S, a, b, aux_sym_5555⟩ := Nat.sInf_mem (s := {n | ∃ S, AuxNs5216 Γ S ∧ W ⊆ S ∧ dim (aux_sym_4531 Γ) S = n})
      ⟨_, S₀, l.1, l.2, rfl⟩
    have := aux_sym_5685 h w (h.2.1 S a) ⟨b, fun c => s1.2 (b.trans (hQ.2 ⟨a, c.trans s2⟩ (s1.1.trans b)))⟩
    simp only [aux_sym_3781]
    omega
  refine ⟨(f.1.subset o).toFinset, le_trans (Nat.cast_le.2 ?_) f.2.1, fun Q hQ => ?_, fun S a b => ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ (f.1.subset o)]; exact Set.ncard_le_ncard o f.1
  · have hQ := (Set.Finite.mem_toFinset _).1 hQ
    obtain ⟨d, S, l, c⟩ := f.2.2 Q (o hQ)
    exact ⟨hQ.1.1, hQ.1.2, d, (l.2 ⟨hQ.1.1, subset_rfl⟩).antisymm l.1.2 ▸ c⟩
  · obtain ⟨Q, aux_sym_1323, aux_sym_1492⟩ := aux_subset_lem_120 h (P := fun Y => AuxNs5216 Γ Y ∧ Y ⊆ V) (fun Y p => h.2.1 Y p.1) ⟨a, b⟩
    exact ⟨Q, (Set.Finite.mem_toFinset _).2 aux_sym_1492, aux_sym_1323⟩

theorem aux_lem_31966 (h : auxDef_3 (aux_sym_4531 Γ) Γ) (hn : ∀ τ ∈ aux_sym_5808 g, aux_sym_9136 M τ ≠ 0) (f : AuxNs1384 Γ K M ω ω' V) :
    auxDef_7562 Γ K M ω ω' V := fun hV d S l => by
  classical
  choose! p hp using fun (W : Set (aux_sym_3628 g)) (hW : auxDef_1201 (aux_sym_4531 Γ) Γ V W) => hW.1.2.1
  refine ⟨f.1.toFinset.image p, le_trans (Nat.cast_le.2 (Finset.card_image_le.trans
    (Set.ncard_eq_toFinset_card _ f.1).ge)) f.2.1, Finset.forall_mem_image.2 fun W hW =>
      (f.1.mem_toFinset.1 hW).2.1 (hp W (f.1.mem_toFinset.1 hW)), fun T t s d' τ hτ => ?_⟩
  obtain ⟨W, o, m, w⟩ := aux_lem_241 h hV l t (by omega) hτ
  have e : ∀ x ∈ W, W ⊆ {τ' | ∃ γ ∈ Γ, τ' = aux_sym_47 γ.1 x} := fun x hx => by_contra fun n => by
    have := aux_sym_5685 h (h.1 _ (aux_sym_60 o.1.1 hx)) o.1 ⟨aux_eq_lem_16479 h o.1.1 hx, n⟩
    omega
  obtain ⟨aux_sym_4711, T₀, l₀, c⟩ := f.2.2 W o
  rw [show dim (aux_sym_4531 Γ) W = 0 by omega] at aux_sym_4711
  refine ⟨⟨p W, Finset.mem_image_of_mem p ((Set.Finite.mem_toFinset _).2 o), e _ (hp W o) m⟩, ?_, T₀,
    ⟨⟨l₀.1.1, l₀.1.2 m⟩, fun T' t' => l₀.2 ⟨t'.1, (e τ m).trans (aux_eq_lem_16479 h (h.2.1 T' t'.1).1 t'.2)⟩⟩, c⟩
  obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (hn τ (aux_sym_60 hV.1 hτ.1))
  obtain ⟨L, l1, aux_sym_1247, aux_sym_2187⟩ := card_of_subfield_complex_lem K.toSubfield Finset.univ (aux_sym_177 M c₀ τ) (n := ⌊ω⌋₊) fun i => by
    obtain ⟨k, P, aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236⟩ := aux_sym_4711 ![c₀, i]
    obtain ⟨L, a, b, c⟩ := of_mvpoly_subfield_lem_2 K.toSubfield aux_sym_5555 aux_sym_3657 (x := aux_sym_9136 M τ ∘ ![c₀, i]) h0 (aux_sym_9236 τ m)
    exact ⟨L, a, b.trans (Nat.le_floor aux_sym_5336), c⟩
  refine ⟨L, l1, by simpa [two_mul] using aux_sym_1247, fun c₁ c => ?_⟩
  have := div_mem (aux_sym_2187 ⟨c, Finset.mem_univ c, rfl⟩) (aux_sym_2187 ⟨c₁, Finset.mem_univ c₁, rfl⟩)
  rwa [aux_sym_177, aux_sym_177, div_div_div_cancel_right₀ h0] at this

theorem aux_lem_150 (f : aux_sym_4831) (hl : AuxNs5727 g M 𝒯) (hG : ringHomComplexDef_52 g M) (hΓ : Over Γ M) (hV : auxDef_14139 (aux_sym_4531 Γ) V) :
    ∃ c : Fin (dim (aux_sym_4531 Γ) V + 1) → aux_sym_6119 g M, ∀ (k : ℕ) (P : MvPolynomial (Fin (dim (aux_sym_4531 Γ) V + 1)) ℂ), P.IsHomogeneous k →
      (∀ τ ∈ V, eval (aux_sym_9136 M τ ∘ c) P = 0) → P = 0 := by
  have aux_sym_3024 := f.fld_1549 g M 𝒯 hl
  obtain ⟨hno, aux_sym_6806⟩ := f.fld_1818 _ _ _ _ _ aux_sym_3024
  obtain ⟨-, -, hidx, -, aux_sym_446, hinv, -, -⟩ := f.fld_1605 g M 𝒯 hl
  obtain ⟨τ₀, h₀⟩ := hV.2.1
  obtain ⟨W, o, m, d⟩ := (aux_sym_779.aux_eq_lem_1774 (a := fun (γ : aux_sym_5458 g) τ => aux_sym_47 γ.1 τ) (W' := V) (f.fld_2251 g M 𝒯 hl Γ hΓ) f.fld_1254 hno
    (fun τ hτ => ⟨aux_eq_lem_2299 f.fld_1768 τ, fun γ _ => ⟨aux_sym_9938 f.fld_1768 γ hτ, fun δ _ => aux_eq_lem_2185 f.fld_1768 δ γ hτ⟩⟩)
    (fun W hW => ⟨eq_of_subgroup_lem_24 f.fld_1768 hidx hinv Γ hW, fun γ _ => aux_sym_446 γ W hW⟩)
    (fun S hS γ _ => (f.fld_2350 g M 𝒯 hl).2.1 S hS γ) (iff_of_subgroup_finset_lem f.fld_1768 hl hΓ)
    (f.fld_2746 _ _ _ _ _ _ _ _ _ aux_sym_3024 (f.fld_438 g M 𝒯 hl hG)).1 hV.1 ⟨hV, subset_rfl, fun _ _ a b => (a.2 b).elim⟩).2 τ₀ h₀
  obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (aux_sym_3024.ne τ₀ (aux_sym_60 hV.1 h₀))
  obtain ⟨j, hj⟩ := ((f.fld_917 _ _ (((f.fld_710 _ _ _ _ _ aux_sym_3024).2 c₀).1 W o.1 ⟨τ₀, m, h0⟩).1).1 (dim (aux_sym_4531 Γ) V)).1
    (d.symm.trans (aux_sym_6806 W c₀ o.1 ⟨τ₀, m, h0⟩)).le
  refine ⟨Fin.cons c₀ j, fun k P hP h => aux_sym_8476 hP fun x => ?_⟩
  have ev : ∀ y : Fin (dim (aux_sym_4531 Γ) V) → ℂ, aeval y (bind₁ (Fin.cons 1 X) P) = eval (Fin.cons 1 y) P := fun y => by
    rw [aeval_bind₁]
    refine congrArg (fun z => eval z P) (funext fun i => ?_)
    exact i.cases (by simp) fun i => by simp
  rw [← ev, hj (bind₁ (Fin.cons 1 X) P) ?_, map_zero]
  rintro _ ⟨τ, ⟨t1, t2⟩, rfl⟩
  rw [aeval_rename, ev]
  exact (mul_eq_zero.1 ((eval_eq_of_mvpoly_complex_lem_13 hP (x := aux_sym_9136 M τ ∘ Fin.cons c₀ j) t2).symm.trans (h τ (o.2.1 t1)))).resolve_left
    (pow_ne_zero _ t2)

theorem aux_lem_12601 (x : aux_sym_4831) (hl : AuxNs5727 g M 𝒯) (hG : ringHomComplexDef_52 g M) (hΓ : Over Γ M) (h : auxDef_3 (aux_sym_4531 Γ) Γ)
    (f : AuxNs1384 Γ K M ω ω' V) : auxDef_10363 Γ K M ω V := fun hV S l => by
  classical
  obtain ⟨c, hc⟩ := aux_lem_150 x hl hG hΓ hV
  let s := f.1.toFinset.filter fun W => dim (aux_sym_4531 Γ) W < dim (aux_sym_4531 Γ) V
  have key : ∀ W ∈ s, ∃ (k : ℕ) (P : MvPolynomial (Fin (dim (aux_sym_4531 Γ) V + 1)) ℂ), (k : ℝ) ≤ ω ∧ P ≠ 0 ∧ P.IsHomogeneous k ∧
      (∀ m, P.coeff m ∈ K.toSubfield) ∧ ∀ τ ∈ W, eval (aux_sym_9136 M τ ∘ c) P = 0 := fun W hW => by
    obtain ⟨a, b⟩ := Finset.mem_filter.1 hW
    have le : dim (aux_sym_4531 Γ) W + 2 ≤ dim (aux_sym_4531 Γ) V + 1 := by omega
    obtain ⟨e, P, aux_sym_5336, aux_sym_5555, ⟨⟨k, aux_sym_3657, aux_sym_9236⟩, aux_sym_4183⟩, aux_sym_7150⟩ := (f.2.2 W (f.1.mem_toFinset.1 a)).1 (c ∘ Fin.castLE le)
    exact ⟨k, rename (Fin.castLE le) P, (Nat.cast_le.2 aux_sym_3657).trans aux_sym_5336, fun e => aux_sym_5555 (rename_injective _ (Fin.castLE_injective le)
      (e.trans (map_zero _).symm)), aux_sym_9236.rename_isHomogeneous, coeff_mem_of_mvpoly_subfield_lem_2 K.toSubfield _ aux_sym_4183, fun τ hτ => by
        rw [eval_rename]; exact aux_sym_7150 τ hτ⟩
  choose! k P p1 p2 aux_sym_838 aux_sym_2364 aux_sym_7726 using key
  have hom := IsHomogeneous.prod s P k aux_sym_838
  refine ⟨∑ W ∈ s, k W, rename c (∏ W ∈ s, P W), ?_, ⟨⟨_, le_rfl, hom.rename_isHomogeneous⟩,
    coeff_mem_of_mvpoly_subfield_lem_2 K.toSubfield _ (aux_sym_122.coeff_prod_mem_of_mvpoly_lem (K := K.toSubfield) s P aux_sym_2364)⟩, ?_, fun T t _ d τ hτ => ?_⟩
  · have a : (s.card : ℝ) ≤ ω := le_trans (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans
      (Set.ncard_eq_toFinset_card _ f.1).ge)) f.2.1
    rw [Nat.cast_sum, sq]
    refine (Finset.sum_le_card_nsmul _ _ _ p1).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right a ((Nat.cast_nonneg _).trans a)
  · by_contra! n
    exact Finset.prod_ne_zero_iff.2 p2 (hc _ _ hom fun τ hτ => by rw [← eval_rename]; exact n τ hτ)
  · obtain ⟨W, o, m, w⟩ := aux_lem_241 h hV l t d hτ
    have hW : W ∈ s := Finset.mem_filter.2 ⟨f.1.mem_toFinset.2 o, w⟩
    rw [eval_rename, map_prod]
    exact Finset.prod_eq_zero hW (aux_sym_7726 W hW τ m)

theorem aux_lem_30524 (x : aux_sym_4831) (zp : auxDef_11364) (hl : AuxNs5727 g M 𝒯) (hG : ringHomComplexDef_52 g M) {C κ} (b : AuxNs203 g M C κ) : AuxNs5246 g M C κ := by
  rintro Γ hΓ V hV δ D e K he hK hc _ _ rfl rfl
  have h := (zp g Γ ⟨M, hl.1, hΓ⟩).1
  have f := (b Γ hΓ V hV).2 δ D e K he hK hc
  exact ⟨aux_lem_12604 h f, aux_lem_12601 x hl hG hΓ h f, aux_lem_31966 h (x.fld_1549 g M 𝒯 hl).ne f⟩

theorem aux_lem_11626 (x : aux_sym_4831) (zp : auxDef_11364) (hG : auxDef_7294) (u : aux_sym_3620.auxDef_122) : auxDef_122 := fun g => by
  obtain ⟨M₀, h₀, h⟩ := ((x.fld_2039 g).aux_decl_400 (hG g)).aux_decl_400 (u g)
  refine ⟨M₀, h₀, fun M hM hd => ?_⟩
  obtain ⟨⟨⟨𝒯, l⟩, ga⟩, C, κ, b⟩ := h M hM hd
  exact ⟨C, κ, aux_lem_30524 x zp l ga b⟩
theorem aux_lem_19710 (x : aux_sym_4831) (zp : auxDef_11364) (good : auxDef_1748) (e : aux_sym_3620.AuxNs2938) : AuxNs2938 := fun g M hM hd =>
  aux_lem_30524 x zp (good g M hM hd).aux_sym_5190 (good g M hM hd).aux_sym_7594 (e g M hM hd)

theorem aux_lem_16626 (x : aux_sym_4831) (hq : ∀ g M, 0 < M → ∀ T, T ∈ aux_sym_1465 g M ↔ aux_sym_6091.finsetCardDef_52 T) (good : auxDef_1748) (aux_sym_1650 : auxDef_8300) (aux_sym_6827 : auxDef_13752)
    (eqn : auxDef_9641) (ht : auxDef_9219) (aux_sym_822 : auxDef_1058) : AuxNs92 := by
  intro g M hM hd Γ hΓ d τ hτ aux_sym_8921
  have aux_sym_1573 := good g M hM hd
  generalize hb : E 20 M = b at aux_sym_1573
  have aux_sym_8675 := aux_sym_1573.aux_sym_7269
  obtain ⟨e1, e2⟩ := aux_sym_6827 g M b aux_sym_1573
  have lv : aux_sym_6091.AuxNs34 g M := ⟨dvd_trans ⟨4, rfl⟩ aux_sym_1573.dvd, ⟨_, aux_sym_1573.aux_sym_5190, hq g M hM⟩, aux_sym_1573.aux_sym_7594, _, e1⟩
  have h := ht g M _ lv ⟨aux_sym_1573.mono (aux_le_lem_6896 30 b), e1, (eqn g M b aux_sym_1573 lv).mono (up le_rfl)⟩
  rw [aux_eq_lem_9873] at h
  have c := aux_sym_822 g M _ (aux_sym_8675.E _) (aux_sym_8093 _ aux_sym_1573.aux_sym_1786) hM (aux_sym_8093 _ aux_sym_1573.le.1) (e1.mono (up le_rfl)) (e2.mono (up le_rfl)) h
  rw [aux_eq_lem_9873] at c
  have aux_sym_5381 : (0 : ℝ) < N.aux_sym_27 g := by exact_mod_cast N.aux_lt_lem_743 g
  have aux_sym_2767 : AuxNs3778 g (1 / N.aux_sym_27 g) (E (3 + (40 + 30)) b) := (aux_sym_1650 g _ b aux_sym_8675 aux_sym_1573.aux_sym_1786 (one_div_pos.2 aux_sym_5381)
    (by rw [one_div, inv_inv]; exact_mod_cast aux_sym_1573.red.2.2)).mono (aux_le_lem_10282 le_rfl)
  have k : 2 * E (3 + (40 + 30)) b + 3 ≤ aux_sym_10288 M := by
    refine le_trans (aux_sym_302 aux_sym_8675 (Le.add (Le.mul Le.aux_sym_373 (Le.aux_decl_256 le_rfl)) Le.aux_sym_373)) ?_
    rw [← hb, aux_eq_lem_9873]
    exact (aux_le_lem_7764 (lt_ack_right 5 M).le _).trans (ack_le_ack le_rfl (by norm_num))
  clear h e1 e2 hb
  generalize E (3 + (40 + 30)) b = B at c aux_sym_2767 k
  generalize aux_sym_10288 M = κ at k
  obtain ⟨𝔥, n, h1, h2, h3, h4⟩ := c d τ hτ aux_sym_8921
  obtain ⟨-, t1, t2⟩ := x.fld_2350 g M _ aux_sym_1573.aux_sym_5190
  obtain ⟨l, -, aux_sym_9222⟩ := t2 τ hτ
  have d1 : 1 ≤ d := by
    obtain ⟨L, _, aux_sym_6691, -⟩ := aux_sym_8921
    exact Module.finrank_pos.trans_le aux_sym_6691
  refine ⟨aux_sym_1032 Γ (aux_sym_3023 M τ), ⟨⟨(iff_of_subgroup_finset_lem x.fld_1768 aux_sym_1573.aux_sym_5190 hΓ _).2 ⟨_, l.1.1, rfl⟩, 1, Γ.one_mem, τ, l.1.2, (aux_sym_324 τ).symm⟩,
    fun S' hS' => ?_⟩, of_subgroup_lem_26 x aux_sym_1573.aux_sym_5190 hΓ (fun τ hτ => (aux_sym_1573.red.1 τ hτ).imp fun _ => aux_sym_1573.red.2.1 _) aux_sym_2767
      ((aux_sym_9222 n).2 ⟨𝔥, h1, h2, h3⟩) ?_⟩
  · obtain ⟨S₀, s0, rfl⟩ := (iff_of_subgroup_finset_lem x.fld_1768 aux_sym_1573.aux_sym_5190 hΓ _).1 hS'.1
    obtain ⟨γ, hγ, τ₀, m, e⟩ := hS'.2
    rintro _ ⟨δ, hδ, y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := l.2 ⟨t1 S₀ s0 γ, τ₀, m, e.symm⟩ hy
    refine ⟨δ * γ, mul_mem hδ hγ, z, hz, (aux_eq_lem_2185 x.fld_1768 δ γ ?_).symm⟩
    obtain ⟨_, -, rfl⟩ := s0
    obtain ⟨ε, -, z', hz', rfl⟩ := hz
    exact aux_sym_9938 x.fld_1768 ε hz'.1
  · have : B * n ^ 2 ≤ (κ * d) ^ κ :=
      calc B * n ^ 2 ≤ B * (B * d ^ B) ^ 2 := by gcongr
        _ = B ^ 3 * d ^ (2 * B) := by ring
        _ ≤ κ ^ κ * d ^ κ := Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega) 3).trans
          (Nat.pow_le_pow_right (by omega) (by omega))) (Nat.pow_le_pow_right d1 (by omega))
        _ = _ := (mul_pow _ _ _).symm
    exact_mod_cast this

end aux_sym_3620.Y
