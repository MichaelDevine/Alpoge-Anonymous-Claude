import Proofs.Scheme.SchemeSheafValuation

noncomputable section
namespace aux_sym_5167.AuxNs99
open aux_sym_6463.V Polynomial CategoryTheory AlgebraicGeometry AuxNs2369
open scoped Polynomial.Bivariate

namespace AuxNs3909
variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ}

theorem aux_lem_29120 (M : AuxNs4790 L) {U : M.X.Opens} {A : Subring L} (h : M.AuxStruct170 U A) : ∃ e : Γ(M.X, U) ≃+* A,
    ∀ a, (e a).1 = M.ι (M.X.presheaf.germ U _ h.2.1 a) := by
  refine ⟨.ofBijective ((M.ι.comp (M.X.presheaf.germ U _ h.2.1).hom).codRestrict A fun a =>
    h.2.2.1.le ⟨_, ⟨_, a, rfl⟩, rfl⟩) ⟨fun a b e => germ_injective_of_isIntegral M.X _ h.2.1
      (M.ι.injective (congrArg Subtype.val e)), fun x => ?_⟩, fun _ => rfl⟩
  obtain ⟨_, ⟨_, a, rfl⟩, e⟩ := h.2.2.1.ge x.2
  exact ⟨a, Subtype.ext e⟩

theorem aux_mem_lem_1421 {C : Subring L} {x y : L} (hx : x ∈ C) (hy : y ∈ C) {p : K[X][Y]}
    (hp : ∀ i j, algebraMap K L ((p.coeff i).coeff j) ∈ C) : aevalAeval x y p ∈ C := by
  rw [p.as_sum_range_C_mul_X_pow, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_mul, map_pow, aevalAeval_C, aevalAeval_Y, aeval_eq_sum_range]
  exact mul_mem (sum_mem fun j _ => by rw [Algebra.smul_def]; exact mul_mem (hp i j) (pow_mem hx j)) (pow_mem hy i)

variable {Q : Fin m → aux_sym_360 K L} {d : Derivation K L L} {k : ℕ} {A : AuxStruct20 Q d k} (S : AuxStruct22 A)

theorem aux_lem_8912 [CharZero K] (h : AuxNs256) {j : Fin A.n} (hj : j ∈ A.J) {b : Bool} {c : AuxStruct121 K L m}
    (hc : c ∈ (A.Δ j).aux_sym_10633 b) : ∃ O ≤ S.U j b, S.X.AuxStruct170 O (c.ring (aux_sym_172 A.ρ j)) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨e, g, z, u, -⟩ := (A.good j hj).aux_sym_7565 b c hc
  have φ : c.φ ∈ (A.Δ j).ring (aux_sym_172 A.ρ j) b := e ▸ ((A.good j hj).mem b).2
  obtain ⟨O, le, hO⟩ := ((h L).2 S.X).1 _ _ ((S.aux_sym_7565 j hj).2.1 b) (c.val c.h)
    (aux_mem_lem_1421 φ z fun i i' => alg_hom_mem_of_subring_lem (g.coeff i i').2) g.ne
  refine ⟨O, le, ?_⟩
  convert hO using 1
  refine le_antisymm (aux_lem_7105.2 ⟨fun a ha => Subring.subset_closure (.inr (alg_hom_mem_of_subring_lem ha)), ?_⟩)
    (Subring.closure_le.2 (Set.insert_subset (aux_sym_6336 (by simp))
      (aux_lem_7105.2 ⟨fun a ha => alg_hom_mem_of_subring_lem ha, Set.range_subset_iff.2 u⟩)))
  rintro _ (rfl | rfl | rfl)
  exacts [Subring.subset_closure (.inr φ), Subring.subset_closure (.inr z), Subring.subset_closure (.inl rfl)]

theorem aux_lem_19661 {O : S.X.X.Opens} {V : S.T.X.Opens} (le : O ≤ S.π ⁻¹ᵁ V) {y : S.X.X} (hy : y ∈ O)
    (h : genericPoint S.X.X ∈ O) (h' : genericPoint S.T.X ∈ V) (x : Γ(S.T.X, V)) :
    S.X.ι (S.X.X.presheaf.germ O _ h (S.π.appLE V O le x)) =
      algebraMap K L (S.T.ι (S.T.X.presheaf.germ V _ h' x)) := by
  rw [← AuxNs409.aux_sym_6782.alg_hom_lem_148 (show S.π y ∈ V from le hy), ← S.compat,
    ← AuxNs409.aux_sym_6782.alg_hom_lem_148 hy, Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.appLE,
    CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply]

def aux_decl_323 : S.X.X.IdealSheafData := ⨅ j, aux_decl_455 S.X.ι (Q j).1

theorem ideal_ne_zero_lem_7 [IsAlgClosed K] [CharZero K] [aux_sym_6047 K L] (h : auxDef_6737) {j : Fin A.n} (hj : j ∈ A.J) {b : Bool}
    {c : AuxStruct121 K L m} (hc : c ∈ (A.Δ j).aux_sym_10633 b) {O : S.X.X.Opens} (le : O ≤ S.π ⁻¹ᵁ S.V j)
    (hO : S.X.AuxStruct170 O (c.ring (aux_sym_172 A.ρ j))) : ∃ a : Γ(S.X.X, O), a ≠ 0 ∧
    S.X.ι (S.X.X.presheaf.germ O _ hO.2.1 a) = c.aux_decl_124 Q ∧ (aux_decl_323 S).ideal ⟨O, hO.1⟩ = Ideal.span {a} ∧
    ((Ideal.Quotient.mk (Ideal.span {a})).comp (S.π.appLE (S.V j) O le).hom).Etale := by
  obtain ⟨-, a, ha, n, aux_sym_4369, mem⟩ := h K L m Q _ c ((A.good j hj).aux_sym_7565 b c hc).2.1
  obtain ⟨e, he⟩ := aux_lem_29120 S.X hO
  obtain ⟨e', aux_sym_7719⟩ := aux_lem_29120 S.T (S.aux_sym_7565 j hj).1
  obtain ⟨a, rfl⟩ := e.surjective a
  have sp : Ideal.span {a} = (Ideal.span {e a}).map e.symm.toRingHom := by
    rw [Ideal.map_span, Set.image_singleton]; simp
  refine ⟨a, fun z => n (by rw [z, map_zero]), (he a).symm.trans ha, Ideal.ext fun y => ?_, ?_⟩
  · rw [aux_decl_323, Scheme.IdealSheafData.ideal_iInf, iInf_apply, Ideal.mem_iInf, Ideal.mem_span_singleton,
      ← map_dvd_iff e, ← Ideal.mem_span_singleton, mem, he]
    refine forall_congr' fun i => (aux_iff_lem_361 hO.2.1).trans (imp_congr_left ⟨fun H z hz => ?_, fun H z => ?_⟩)
    · obtain ⟨z', e⟩ := e.surjective ⟨z, hz⟩
      exact (congrArg (Q i).1 ((congrArg Subtype.val e).symm.trans (he z'))).trans_le (H z')
    · exact (congrArg (Q i).1 (he z)).symm.trans_le (H _ (e z).2)
  · have := RingHom.Etale.respectsIso.1 _ (Ideal.quotientEquiv _ _ e.symm sp)
      (RingHom.Etale.respectsIso.2 _ e' (RingHom.etale_algebraMap.2 aux_sym_4369))
    convert this using 1
    ext x
    have : e (S.π.appLE (S.V j) O le x) = algebraMap (aux_sym_172 A.ρ j) _ (e' x) := by
      apply Subtype.ext
      rw [alg_hom_eq_of_subring_lem_4, he, aux_sym_7719]
      exact aux_lem_19661 S le hO.2.1 _ _ x
    change Ideal.Quotient.mk _ (S.π.appLE (S.V j) O le x) = Ideal.Quotient.mk _ (e.symm (algebraMap _ _ (e' x)))
    rw [← this, e.symm_apply_apply]

theorem aux_le_lem_1449 {j : Fin A.n} (hj : j ∈ A.J) (b : Bool) : S.U j b ≤ S.π ⁻¹ᵁ S.V j := by
  rw [(S.aux_sym_7565 j hj).2.2]
  cases b
  exacts [le_sup_left, le_sup_right]

end AuxNs3909
open AuxNs3909

theorem aux_lem_21141 (h : AuxStruct156) : schemeIdealDef_2 := by
  intro K L _ _ _ _ _ _ m Q d k A S _ _
  choose j hj b c hc O mem le hO using S.aux_sym_2433
  choose a n ha sp aux_sym_4369 using fun y =>
    ideal_ne_zero_lem_7 S h.aux_sym_9361 (hj y) (hc y) ((le y).trans (aux_le_lem_1449 S (hj y) _)) (hO y)
  refine ⟨_, (aux_decl_323 S).subschemeι, fun y => S.X.X.presheaf.germ (O y) _ (hO y).2.1 (a y), inferInstance,
    aux_lem_316 _ _ fun y => ⟨⟨O y, (hO y).1⟩, ⟨_, (S.aux_sym_7565 _ (hj y)).1.1⟩, _, mem y, sp y ▸ aux_sym_4369 y⟩,
    fun y => ⟨⟨O y, (hO y).1⟩, (hO y).2.1, a y, mem y, ?_, fun w hw => ?_⟩, fun i hi β χ hχ y hy => ?_,
    fun y => aux_lem_425 _ _ (sp y) (mem y)⟩
  · rw [Scheme.IdealSheafData.ker_subschemeι, sp]
  · exact of_sheaf_ideal_lem_2 _ _ _ (sp y) (sp w) hw (mem w) (n y) (n w)
  · obtain ⟨O', le', h_step_27837⟩ := aux_lem_8912 S h.projective hi hχ
    obtain ⟨a', n', ha', h_step_34343, -⟩ := ideal_ne_zero_lem_7 S h.aux_sym_9361 hi hχ (le'.trans (aux_le_lem_1449 S hi _)) h_step_27837
    obtain ⟨u, v, w⟩ := of_sheaf_ideal_lem_2 _ (hO y).2.1 h_step_27837.2.1 (sp y) h_step_34343 (mem y) ((h_step_27837.2.2.2 y).2 hy) (n y) n'
    dsimp only
    rw [one_mul, ← ha', ← map_div₀]
    exact ⟨(_root_.map_ne_zero _).2 u, ⟨_, v, rfl⟩, ⟨_, w, map_inv₀ _ _⟩⟩

end aux_sym_5167.AuxNs99
