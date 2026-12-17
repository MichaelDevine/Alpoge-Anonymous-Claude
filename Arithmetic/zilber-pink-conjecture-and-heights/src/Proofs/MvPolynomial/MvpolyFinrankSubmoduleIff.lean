import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixComplex57
import Proofs.Measure.MeasureDerivFilterEq
import Proofs.Submodule.FinrankSubmoduleLinearMapEq2
import Proofs.General.Det5

set_option autoImplicit false

namespace aux_sym_3620.aux_sym_10360

open AuxNs1566.K AuxNs1566.K.AuxNs2291 AuxNs1566.K.FinrankLinearMapNs2 AuxNs1566.K.MatrixDetNs42 AuxNs1566.K.AuxNs4438 AuxNs1566.K.AuxNs5645 Set Module Function
open AuxNs6402 (aux_sym_6047 W pull aux_decl_266 aux_sym_10453 listDef_44 AuxNs423)

variable {I κ : Type} {n d : ℕ} {L : List (aux_sym_6047 I)}

theorem aux_iff_lem_1019 {e : Fin n × I ↪ κ} {f : aux_sym_6047 κ} : f ∈ aux_sym_1175 e L ↔ ∃ i, ∃ h ∈ L, pull (fun j => e (i, j)) h = f := by
  simp [aux_sym_1175]

theorem aux_lem_22960 (e : Fin n × I ↪ κ) (i : Fin n) {f : aux_sym_6047 I} (h : f ∈ W L ^ d) :
    aux_sym_7951 (aux_sym_8582 (aux_sym_1175 e L)) d fun x => f (x ∘ fun j => e (i, j)) :=
  aux_lem_6654 (C := aux_sym_8582 L) (D := aux_sym_8582 (aux_sym_1175 e L)) _ (fun _ _ => trivial) (by
    rintro _ (⟨j, rfl⟩ | u)
    exacts [Or.inl ⟨e (i, j), rfl⟩, Or.inr (aux_iff_lem_1019.2 ⟨i, _, u, rfl⟩)]) (mem_of_list_lem_23 d f h)

theorem aux_lem_24185 {L' : List (aux_sym_6047 I)} (h : ∀ u ∈ L, u ∈ L') {f : aux_sym_6047 I} (hf : f ∈ W L ^ d) : f ∈ W L' ^ d :=
  mem_of_list_lem_10 (aux_sym_8257 (C := aux_sym_8582 L) (C' := aux_sym_8582 L') subset_rfl (union_subset_union_right _ h) (mem_of_list_lem_23 d f hf))

theorem aux_iff_lem_1380 {f : aux_sym_10302 I} : aux_sym_5576 L d f ↔ normDef_36 (aux_sym_8582 L) d f :=
  ⟨fun h => (iff_of_complex_lem_19 d f).2 ⟨mem_of_list_lem_23 d _ h.1, mem_of_list_lem_23 d _ h.2⟩,
    fun h => ((iff_of_complex_lem_19 d f).1 h).imp mem_of_list_lem_10 mem_of_list_lem_10⟩

theorem aux_lem_31108 (e : Fin n × I ↪ κ) (i : Fin n) {f : aux_sym_10302 I} (h : aux_sym_5576 L d f) :
    normDef_36 (aux_sym_8582 (aux_sym_1175 e L)) d fun x => f (x ∘ fun j => e (i, j)) := (iff_of_complex_lem_19 d _).2 ⟨aux_lem_22960 e i h.1, aux_lem_22960 e i h.2⟩

variable [Fintype I] [Fintype κ]

theorem aux_sym_2740 (L : List (aux_sym_6047 κ)) (l : (κ → ℝ) →L[ℝ] ℝ) : aux_sym_7951 (aux_sym_8582 L) 1 l :=
  aux_lem_10107 (C := aux_sym_8582 L) (F := id) (fun i => .gen (Or.inl ⟨i, rfl⟩)) l

theorem of_list_lem_13 {L : List (aux_sym_6047 κ)} (h : ∀ f ∈ L, aux_sym_10453 f) : auxDef_101 (aux_sym_8582 L) := ⟨isOpen_univ, by
  rintro g (⟨i, rfl⟩ | hg)
  exacts [(contDiff_apply ℝ ℝ i).contDiffOn, (h g hg 1).contDiffOn]⟩

theorem aux_mem_lem_2366 (e : Fin n × I ↪ κ) (h : ∀ f ∈ L, aux_sym_10453 f) : ∀ f ∈ aux_sym_1175 e L, aux_sym_10453 f := fun f hf k => by
  obtain ⟨i, g, hg, rfl⟩ := aux_iff_lem_1019.1 hf
  exact (h g hg k).comp (contDiff_pi.2 fun j => contDiff_apply ℝ ℝ _)

theorem deriv_lem_6 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : (I → ℝ) → V} (h : ContDiff ℝ 1 f) (ε : I → κ)
    (x ζ : κ → ℝ) : fderiv ℝ (fun x => f (x ∘ ε)) x ζ = fderiv ℝ f (x ∘ ε) (ζ ∘ ε) := by
  rw [HasFDerivAt.fderiv (f := fun x => f (x ∘ ε)) ((h.differentiable one_ne_zero _).hasFDerivAt.comp x
    (ContinuousLinearMap.pi fun j => (.proj (ε j) : (κ → ℝ) →L[ℝ] ℝ)).hasFDerivAt)]
  rfl

variable [DecidableEq I] [DecidableEq κ]

theorem sum_eq_of_norm_lem {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (l : (I → ℝ) →L[ℝ] V) (η : I → ℝ) :
    l η = ∑ k, η k • l (Pi.single k 1) := by
  conv_lhs => rw [pi_eq_sum_univ' η]
  simp only [map_sum, map_smul]

theorem aux_lem_14436 (e : Fin n × I ↪ κ) (h : listDef_44 d L) : listDef_44 d (aux_sym_1175 e L) := fun f hf =>
  ⟨aux_mem_lem_2366 e (fun g hg => (h g hg).1) f hf, fun j => by
    obtain ⟨i, g, hg, rfl⟩ := aux_iff_lem_1019.1 hf
    exact mem_of_list_lem_10 (.congr (fun x _ => (deriv_lem_6 ((h g hg).1 1) _ x _).trans (sum_eq_of_norm_lem _ _))
      (sum_lem_34 Finset.univ fun k => aux_lem_31517 (aux_lem_22960 e i ((h g hg).2 k)) _))⟩

theorem aux_lem_20196 (h : listDef_44 d L) (h2 : 2 ≤ d) : aux_sym_8530 (aux_sym_8582 L) d fun _ => ContinuousLinearMap.id ℝ _ := by
  refine ⟨of_list_lem_13 fun g hg => (h g hg).1, fun _ _ => bijective_id, ?_, ?_, fun x _ ζ u => ?_⟩
  · rintro _ (⟨i, rfl⟩ | hg) e
    · exact .congr (fun x _ => by rw [(hasFDerivAt_apply i x).fderiv]; rfl) (.mono d.zero_le (.const (e i)))
    · exact .congr (fun x _ => sum_eq_of_norm_lem _ e) (sum_lem_34 Finset.univ fun k => aux_lem_31517 (mem_of_list_lem_23 d _ ((h _ hg).2 k)) _)
  · obtain ⟨ρ, a, b⟩ := (aux_lem_24085 (Y := I → ℝ) h2).aux_sym_8427
    obtain ⟨f, u, v⟩ := aux_eq_lem_11696 (C := aux_sym_8582 L) id 1 (by rintro _ ⟨l, rfl⟩; exact ⟨l, aux_sym_2740 L l, fun _ _ => rfl⟩) a
    exact ⟨ρ, .congr v (one_mul d ▸ u), b⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 u
    exact ⟨_, Or.inl ⟨i, rfl⟩, by rw [(hasFDerivAt_apply i x).fderiv]; exact hi⟩

omit [DecidableEq κ] in
theorem aux_iff_lem_395 {L : List (aux_sym_6047 κ)} (hL : auxDef_101 (aux_sym_8582 L)) {H : κ → aux_sym_6047 κ} (h : ∀ i, aux_sym_7951 (aux_sym_8582 L) d (H i)) (p : κ → ℝ) :
    AuxNs6402.aux_sym_8954 H p ↔ Injective (fderiv ℝ (fun x i => H i x) p) := by
  rw [fderiv_pi fun i => deriv_lem_23 hL (h i) (mem_univ p), injective_iff_map_eq_zero]
  exact forall_congr' fun ζ => imp_congr_left funext_iff.symm

theorem aux_lem_7467 {c b S : ℕ} (h : aux_sym_6304 L c b) (hL : ∀ f ∈ L, aux_sym_10453 f) (e : Fin n × I ↪ κ) (h1 : b ≤ S) (h2 : n ≤ S) :
    aux_sym_8569 (aux_sym_8582 (aux_sym_1175 e L)) fun M => AuxNs6402.aux_sym_8248 c (max M S) := by
  intro M V _ _ _ hM
  let g := (Module.finBasis ℝ V).equivFunL
  let φ := ((ContinuousLinearEquiv.refl ℝ (κ → ℝ)).prodCongr g).trans
    (ContinuousLinearEquiv.sumPiEquivProdPi ℝ κ (Fin (finrank ℝ V)) fun _ => ℝ).symm
  have aux_sym_10448 := of_list_lem_13 (aux_mem_lem_2366 (e.trans (Embedding.inl (β := Fin (finrank ℝ V)))) hL)
  refine of_deriv_lem_4 φ 1 M _ aux_sym_10448 (isOpen_univ.prod isOpen_univ) (fun _ _ => trivial) φ.injective.injOn
    (fun y _ => ⟨φ.differentiableAt, by rw [φ.fderiv]; exact φ.bijective⟩) ?_ fun V' _ _ _ F hF Z aux_sym_5944 => ?_
  · rintro _ (⟨_, ⟨i, rfl⟩ | u, rfl⟩ | ⟨l, rfl⟩)
    · exact ⟨_, .gen (Or.inl ⟨.inl i, rfl⟩), fun _ _ => rfl⟩
    · obtain ⟨i, f, hf, rfl⟩ := aux_iff_lem_1019.1 u
      exact ⟨_, .gen (Or.inr (aux_iff_lem_1019.2 ⟨i, f, hf, rfl⟩)), fun _ _ => rfl⟩
    · exact ⟨_, aux_sym_2740 _ ((l.comp (.snd ℝ _ _)).comp φ.symm.toContinuousLinearMap), fun y _ =>
        congrArg (fun p : _ × V => l p.2) (φ.symm_apply_apply y).symm⟩
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · exact Nat.zero_le _
  obtain ⟨u⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
    (LinearEquiv.ofBijective (fderiv ℝ F z).toLinearMap (aux_sym_5944 z hz).2.2).finrank_eq.symm
  have pu := fun i => hF ((ContinuousLinearMap.proj (φ := fun _ => ℝ) i).comp u.toContinuousLinearMap)
  refine h _ n _ (max M S) (fun i x => u (F x) i) Z (le_max_of_le_right h1) (le_max_of_le_left (by simpa using hM))
    (le_max_of_le_right h2) (fun i => mem_of_list_lem_10 ((pu i).mono (by omega))) fun p hp =>
      ⟨fun i => by rw [(aux_sym_5944 p hp).2.1, map_zero]; rfl, (aux_iff_lem_395 aux_sym_10448 pu p).2 ?_⟩
  show Injective (fderiv ℝ (u ∘ F) p)
  rw [u.comp_fderiv]
  exact u.injective.comp (aux_sym_5944 p hp).2.2.1

theorem aux_le_lem_3308 {a b x y : ℕ} (h : a ≤ b) (h' : x ≤ y) : AuxNs6402.aux_sym_8248 a x ≤ AuxNs6402.aux_sym_8248 b y := (AuxNs6402.A.aux_lem_12351.2.2 a b x y).2.1 h h'
theorem aux_eq_lem_7971 (a b x : ℕ) : AuxNs6402.aux_sym_8248 a (AuxNs6402.aux_sym_8248 b x) = AuxNs6402.aux_sym_8248 (a + b) x := (AuxNs6402.A.aux_lem_12351.2.2 a b x x).1
theorem aux_sym_2364 {x : ℕ} (h : 16 ≤ x) : x ^ 4 ≤ 2 ^ x := (AuxNs6402.A.aux_lem_12351.2.2 0 0 x x).2.2 h

theorem aux_lem_663 : listDef_32 := by
  intro I _ _ L b hb hl hL κ _ _ n e S H P h1 h2 h3 hH hP
  have a := aux_sym_2364 (hb.trans h1)
  have c : ∀ T : List (Fin n), AuxNs423 b (T.flatMap fun i => L.map (pull fun j => e (i, j))) := fun T => by
    induction T with
    | nil => trivial
    | cons i T ih => exact ((AuxNs6402.A.aux_lem_12351.1 κ _ b 0).2.2.2.2.2.2.1
        (((AuxNs6402.A.aux_lem_12351.1 I L b 0).2.2.2.2.2.2.1 hL).2.2.2 κ _)).2.2.1 _ ih
  have l : (aux_sym_1175 e L).length ≤ S * S := by simpa [aux_sym_1175] using Nat.mul_le_mul h3 (hl.trans h1)
  have s : S * S + S ≤ S ^ 4 := by nlinarith [show S ^ 4 = S * S * (S * S) by ring, show 16 * 16 ≤ S * S by nlinarith]
  exact (AuxNs6402.aux_sym_214.aux_sym_1114.1 κ (2 ^ S) (aux_sym_1175 e L) H P ⟨by omega, by omega, ((AuxNs6402.A.aux_lem_12351.1 κ _ b 0).2.2.2.2.2.2.1 (c _)).2.1 _
    (by omega)⟩ (fun i => aux_lem_19003 _ (by omega) (hH i)) hP).trans_eq (aux_eq_lem_7971 3 1 S)

theorem aux_lem_10676 : auxDef_6581 := by
  intro I _ _ L c b hb hc hL h
  refine ⟨⟨fun {κ} _ _ S L₁ => b ≤ S ∧ Fintype.card κ ≤ S ∧ ∃ n ≤ S, ∃ e : Fin n × I ↪ κ, ∀ f, f ∈ L₁ ↔ f ∈ aux_sym_1175 e L,
    hc, ?_⟩, fun κ _ _ e S h1 h2 => ⟨h1, h2, 1, by omega, (Equiv.uniqueProd I (Fin 1)).toEmbedding.trans e,
      fun f => by simp [aux_iff_lem_1019]⟩⟩
  rintro κ _ _ S L₁ ⟨h1, h2, n, h3, e, he⟩
  refine ⟨by omega, h2, fun f hf => (aux_lem_14436 e hL f ((he f).1 hf)).imp_right fun u j =>
    aux_lem_19003 _ h1 (aux_lem_24185 (fun g hg => (he g).2 hg) (u j)), fun S' u => ⟨by omega, by omega, n, by omega, e, he⟩,
    ⟨by omega, by simp only [Fintype.card_option, Fintype.card_sum]; omega, n + n, by omega,
      (((finSumFinEquiv.symm.prodCongr (Equiv.refl I)).trans (Equiv.sumProdDistrib _ _ _)).toEmbedding.trans
        (e.sumMap e)).trans Embedding.some, fun f => ?_⟩,
    fun H P hH => h κ n e S H P h1 h2 h3 fun i => aux_lem_24185 (fun g hg => (he g).1 hg) (hH i)⟩
  simp only [List.mem_append, List.mem_map, he, aux_iff_lem_1019]
  rw [finSumFinEquiv.surjective.exists, Sum.exists]
  simp only [Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
    Equiv.symm_apply_apply]
  exact or_congr ⟨fun ⟨_, ⟨i, g, u, v⟩, w⟩ => ⟨i, g, u, w ▸ v ▸ rfl⟩, fun ⟨i, g, u, w⟩ => ⟨_, ⟨i, g, u, rfl⟩, w⟩⟩
    ⟨fun ⟨_, ⟨i, g, u, v⟩, w⟩ => ⟨i, g, u, w ▸ v ▸ rfl⟩, fun ⟨i, g, u, w⟩ => ⟨_, ⟨i, g, u, rfl⟩, w⟩⟩

theorem eq_of_complex_lem_799 (l : ℂ →L[ℝ] ℝ) {f : aux_sym_10302 I} (h : auxDef_11768 f) (j : I) : aux_decl_266 j (fun x => l (f x)) = fun x => l (derivDef_5 j f x) :=
  funext fun x => by
    rw [aux_decl_266, HasFDerivAt.fderiv (f := fun x => l (f x))
      (l.hasFDerivAt.comp x ((h 1).differentiable (by simp) x).hasFDerivAt)]; rfl

theorem aux_lem_21743 : mvpolyComplexNormDef_13 := by
  intro I _ _ L D D' f f'
  have aux_sym_2745 : ∀ (d : ℕ) (z : ℂ), aux_sym_5576 L d fun _ => z := fun d z => aux_iff_lem_1380.2 fun l => .mono d.zero_le (.const _)
  have mono : ∀ {d d' g}, aux_sym_5576 L d g → d ≤ d' → aux_sym_5576 L d' g := fun h u => h.imp (aux_lem_19003 L u) (aux_lem_19003 L u)
  have add : ∀ {d g g'}, aux_sym_5576 L d g → aux_sym_5576 L d g' → aux_sym_5576 L d (g + g') := fun h u => ⟨add_mem h.1 u.1, add_mem h.2 u.2⟩
  have mul : ∀ {d d' g g'}, aux_sym_5576 L d g → aux_sym_5576 L d' g' → aux_sym_5576 L (d + d') (g * g') := fun h u =>
    aux_iff_lem_1380.2 ((aux_lem_6537 _ _).2.2.2.2.2.2 _ _ _ _ (aux_iff_lem_1380.1 h) (aux_iff_lem_1380.1 u))
  refine ⟨aux_sym_2745 D, fun u hu => ⟨hu, zero_mem _⟩, fun h => ⟨mono h, add h, mul h, ?_, fun L' u => h.imp (aux_lem_24185 u) (aux_lem_24185 u),
    fun α hα => ?_⟩, fun ν F P hF hP => ?_, fun ν _ F => ?_⟩
  · rw [two_mul, pow_add, funext fun x => Complex.sq_norm (f x)]
    exact add_mem (Submodule.mul_mem_mul h.1 h.1) (Submodule.mul_mem_mul h.2 h.2)
  · have a := ((AuxNs6402.A.aux_lem_12351.1 I L α D).2.2.2.2.2.2.2 hα).1
    have s : auxDef_11768 f := fun k => Complex.equivRealProdCLM.comp_contDiff_iff.1 (((a _ h.1).1 k).prodMk ((a _ h.2).1 k))
    exact ⟨s, fun j => ⟨eq_of_complex_lem_799 Complex.reCLM s j ▸ (a _ h.1).2 j, eq_of_complex_lem_799 Complex.imCLM s j ▸ (a _ h.2).2 j⟩⟩
  · classical
    have aux_sym_9569 : ∀ a k, aux_sym_5576 L (k * D) (F a ^ k) := fun a k => by
      induction k with
      | zero => exact aux_sym_2745 _ 1
      | succ k ih => rw [pow_succ, add_one_mul]; exact mul ih (hF a)
    have pr : ∀ (s : Finset ν) (m : ν →₀ ℕ), aux_sym_5576 L ((∑ a ∈ s, m a) * D) (∏ a ∈ s, F a ^ m a) := fun s m => by
      induction s using Finset.induction_on with
      | empty => exact aux_sym_2745 _ 1
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, add_mul]; exact mul (aux_sym_9569 a _) ih
    rw [show (fun x => MvPolynomial.eval (fun a => F a x) P) = ∑ m ∈ P.support, (fun _ => P.coeff m) *
      ∏ a ∈ m.support, F a ^ m a from funext fun x => by simp [MvPolynomial.eval_eq]]
    exact Finset.sum_induction _ _ (fun _ _ => add) (aux_sym_2745 _ 0) fun m hm => mono (mul (aux_sym_2745 0 _) (pr _ m))
      ((zero_add _).le.trans (Nat.mul_le_mul_right D ((MvPolynomial.le_totalDegree hm).trans hP)))
  obtain ⟨L', hL⟩ : ∃ L' : List (aux_sym_6047 I), ∀ g, g ∈ L' ↔ g ∈ L ∨ ∃ a, g = (fun x => (F a x).re) ∨ g = fun x => (F a x).im :=
    ⟨L ++ Finset.univ.toList.flatMap fun a => [fun x => (F a x).re, fun x => (F a x).im], fun g => by simp⟩
  have sub := fun u (h : u ∈ L) => (hL u).2 (Or.inl h)
  refine ⟨L', fun g => (hL g).1, sub, fun a => ⟨mem_of_list_lem_10 (.gen (Or.inr ((hL _).2 (Or.inr ⟨a, Or.inl rfl⟩)))),
    mem_of_list_lem_10 (.gen (Or.inr ((hL _).2 (Or.inr ⟨a, Or.inr rfl⟩))))⟩, fun h hF g hg => ?_⟩
  rcases (hL g).1 hg with u | ⟨a, rfl | rfl⟩
  · exact (h g u).imp_right fun v j => aux_lem_24185 sub (v j)
  · exact ⟨fun k => Complex.reCLM.contDiff.comp ((hF a).1 k), fun j => (eq_of_complex_lem_799 Complex.reCLM (hF a).1 j).symm ▸ ((hF a).2 j).1⟩
  · exact ⟨fun k => Complex.imCLM.contDiff.comp ((hF a).1 k), fun j => (eq_of_complex_lem_799 Complex.imCLM (hF a).1 j).symm ▸ ((hF a).2 j).2⟩

end aux_sym_3620.aux_sym_10360
