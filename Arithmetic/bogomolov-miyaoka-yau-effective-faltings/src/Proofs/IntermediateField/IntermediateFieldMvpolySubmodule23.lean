import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank26
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrankEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section

variable {L Ω K W σ : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] [AddCommGroup W] [Module K W]
  [IsAlgClosed K] {o : aux_sym_1238 σ} {G : Finset W} {e : Basis σ K W} {M : σ → AuxNs190 K} {E E' : AuxNs190 K} {i : σ}

variable (L Ω o G e M E i) in
def aux_sym_6738 : Prop := ∃ H : Finset W, (∀ h ∈ H, (∀ j, aux_sym_8865 o i j → e.repr h j = 0) ∧ ∀ V, Over L Ω V →
  h ∈ aux_sym_208 V (aux_decl_53 E V) (G : Set W)) ∧ aux_sym_6166 (H.image (e.repr · i)) ∧ aux_sym_7859 L Ω (aux_decl_224 K (H.image (e.repr · i))) (M i + E)

theorem aux_sym_6738.mul (h : aux_sym_6738 L Ω o G e M E i) {R : Finset K} (nR : aux_sym_6166 R) (s : aux_sym_7859 L Ω E' (E + aux_decl_224 K R)) :
    aux_sym_6738 L Ω o G e M E' i := by
  obtain ⟨H, h1, h2, h3⟩ := h
  have e1 : (R • H).image (e.repr · i) = R * H.image (e.repr · i) := by
    ext a
    simp only [Finset.mem_image, Finset.mem_smul, Finset.mem_mul]
    constructor
    · rintro ⟨_, ⟨r, hr, h, hh, rfl⟩, rfl⟩
      exact ⟨r, hr, _, ⟨h, hh, rfl⟩, by simp⟩
    · rintro ⟨r, hr, _, ⟨h, hh, rfl⟩, rfl⟩
      exact ⟨_, ⟨r, hr, h, hh, rfl⟩, by simp⟩
  refine ⟨R • H, fun w hw => ?_, e1 ▸ nR.mul h2, fun V hV => ?_⟩
  · obtain ⟨r, hr, h, hh, rfl⟩ := Finset.mem_smul.mp hw
    refine ⟨fun j hj => by simp [(h1 h hh).1 j hj], fun V hV => aux_lem_607 r ?_ ((h1 h hh).2 V hV)⟩
    rw [s V hV, aux_lem_32305, mul_comm]
    exact mul_le_mul' le_rfl (alg_hom_le_of_finset_lem nR V hr)
  · rw [e1, eq_of_finset_lem_273 nR h2, h3 V hV, aux_lem_32305, aux_lem_32305, s V hV, aux_lem_32305, mul_comm, mul_assoc]

theorem aux_lem_8931 (hc : AuxNs423 L Ω o G e M) (i : σ) {G' : Finset W} {S : Finset K} (h : ∀ V γ w, w ∈ aux_sym_208 V γ (G' : Set W) ↔
    w ∈ Submodule.span K (e '' {j | ¬aux_sym_8865 o i j}) ∧ w ∈ aux_sym_208 V (γ * aux_decl_53 (aux_decl_224 K S) V) (G : Set W)) :
    aux_sym_6738 L Ω o G e M (aux_decl_224 K S) i := by
  have h1 : ∀ g ∈ G', (∀ j, aux_sym_8865 o i j → e.repr g j = 0) ∧ ∀ V, g ∈ aux_sym_208 V (aux_decl_53 (aux_decl_224 K S) V) (G : Set W) := fun g hg =>
    ⟨fun j hj => by
      by_contra hn
      exact e.mem_span_image.mp ((h ⊤ 1 g).mp (aux_mem_lem_122 hg)).1 (Finsupp.mem_support_iff.mpr hn) hj,
    fun V => by simpa using ((h V 1 g).mp (aux_mem_lem_122 hg)).2⟩
  have ge : ∀ V, Over L Ω V → ∀ γ, (∀ g ∈ G', V.valuation (e.repr g i) ≤ γ) → aux_decl_53 (M i + aux_decl_224 K S) V ≤ γ := by
    intro V hV γ hγ
    obtain ⟨a, -, ha⟩ := aux_ne_zero_lem_979 (M i) V
    obtain ⟨u, -, hu⟩ := aux_ne_zero_lem_979 (aux_decl_224 K S) V
    obtain ⟨z, hz, hm⟩ := ((hc i).2 V hV a).mpr ha.le
    have z0 : e.repr z i = 0 := by
      by_contra hn
      exact aux_sym_8865.aux_lem_334 o i (e.mem_span_image.mp hz (Finsupp.mem_support_iff.mpr hn))
    have := (h V 1 (u • (a • e i + z))).mpr ⟨Submodule.smul_mem _ _ (add_mem (Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, aux_sym_8865.aux_lem_334 o i, rfl⟩)) (Submodule.span_mono (Set.image_mono fun j hj h' =>
        aux_sym_8865.aux_lem_334 o i (aux_sym_8865.trans h' hj)) hz)), aux_lem_607 u (by simp [hu]) hm⟩
    have := aux_le_lem_72 (γ' := γ) (by rintro _ ⟨g, hg, rfl⟩; exact hγ g hg) (aux_sym_206 (e.coord i) this)
    rw [aux_lem_32305, ← ha, ← hu, mul_comm]
    simpa [z0] using this
  have n : aux_sym_6166 (G'.image (e.repr · i)) := by
    by_contra hn
    refine (aux_sym_9487 _ _).not_ge (ge ⊤ aux_lem_4204 0 fun g hg => ?_)
    by_contra h0
    exact hn ⟨_, Finset.mem_image_of_mem _ hg, fun e0 => h0 (by simp [e0])⟩
  refine ⟨G', fun g hg => ⟨(h1 g hg).1, fun V _ => (h1 g hg).2 V⟩, n, fun V hV => le_antisymm ?_
    (ge V hV _ fun g hg => alg_hom_le_of_finset_lem n V (Finset.mem_image_of_mem _ hg))⟩
  obtain ⟨s, hs, aux_sym_4847⟩ := alg_hom_eq_of_finset_lem_5 (K := K) n V
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨u, u0, hu⟩ := aux_ne_zero_lem_979 (aux_decl_224 K S) V
  have := ((hc i).2 V hV (u⁻¹ * e.repr g i)).mp ⟨u⁻¹ • (g - e.repr g i • e i), Submodule.smul_mem _ _
    (e.mem_span_image.mpr fun j hj => ?_), ?_⟩
  · rw [← aux_sym_4847, aux_lem_32305, ← hu, mul_comm]
    rwa [map_mul, map_inv₀, inv_mul_le_iff₀ (hu ▸ aux_sym_9487 _ V)] at this
  · have hj := Finsupp.mem_support_iff.mp hj
    have ne : j ≠ i := by rintro rfl; simp at hj
    refine (aux_sym_8865.aux_sym_134 o ne).resolve_right fun hb => hj ?_
    simp [(h1 g hg).1 j hb, ne]
  · rw [mul_smul, ← smul_add, add_sub_cancel]
    exact aux_lem_607 _ (by rw [map_inv₀, hu, inv_mul_cancel₀ (aux_ne_zero_lem_924 _ V)]) ((h1 g hg).2 V)

omit [IsAlgClosed K] in
theorem finset_exists_lem_19 (h : ∀ i, aux_sym_6738 L Ω o G e M E i) : ∃ H : σ → Finset (σ →₀ K), AuxNs4599 L Ω o G e M E H := by
  choose H h1 h2 using h
  refine ⟨fun i => (H i).image e.repr, fun i => ⟨fun w hw => ?_, by rw [Finset.image_image]; exact h2 i⟩⟩
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hw
  refine ⟨(h1 i g hg).1, fun V hV => ?_⟩
  have : (e.repr g).sum (fun j a => algebraMap K K a • e j) = g := e.linearCombination_repr g
  rw [this]
  exact (h1 i g hg).2 V hV

theorem finset_list_mem_lem_2 {J : Type} (q : J → List K) (h : ∀ j, AuxNs2755 Ω (q j)) (s : Finset J) : ∃ l : List K, AuxNs2755 Ω l ∧
    ∀ j ∈ s, ∃ Q : Finset K, aux_sym_6166 Q ∧ aux_sym_7859 L Ω (listSumDef_10 K l) (listSumDef_10 K (q j) + aux_decl_224 K Q) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp [AuxNs2755], by simp⟩
  | insert k s _ ih =>
    obtain ⟨l, h1, h2⟩ := ih
    refine ⟨q k ++ l, fun u hu => (List.mem_append.mp hu).elim (h k u) (h1 u), fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · obtain ⟨Q, n, s⟩ := finset_exists_of_list_lem (L := L) (Ω := Ω) (K := K) l
      exact ⟨Q, n, fun V hV => by rw [eq_of_list_lem_118, aux_lem_32305, aux_lem_32305, s V hV]⟩
    · obtain ⟨Q, n, s⟩ := finset_exists_of_list_lem (L := L) (Ω := Ω) (K := K) (q k)
      obtain ⟨Q', n', s'⟩ := h2 j hj
      exact ⟨Q * Q', n.mul n', fun V hV => by
        rw [eq_of_list_lem_118, aux_lem_32305, aux_lem_32305, s V hV, s' V hV, aux_lem_32305, eq_of_finset_lem_273 n n', mul_left_comm]⟩

end

theorem aux_sym_2086 : AuxNs3760 := by
  intro aux_sym_9179 h_step_6291 h_step_1523 hSub L Ω K _ _ _ _ _ t x ht hx B hB W σ _ _ _ o G e M hc o' M' hc' X
  have := hx.closed
  have := Module.Finite.of_basis e
  have hF := aux_sym_9179 L Ω K t x ht hx B hB
  have one : ∀ (o : aux_sym_1238 σ) M, AuxNs423 L Ω o G e M → ∀ i, ∃ q : List K, AuxNs2755 Ω q ∧ ∀ (l : List K) (Q : Finset K), aux_sym_6166 Q →
      aux_sym_7859 L Ω (listSumDef_10 K l) (listSumDef_10 K q + aux_decl_224 K Q) → aux_sym_6738 L Ω o G e M (X + listSumDef_10 K (x :: l)) i ∧
        0 < B (aux_sym_347 K t) (M i + (X + listSumDef_10 K (x :: l))) := fun o M hc i => by
    obtain ⟨G', S, -, h⟩ := hSub L Ω K t x ht hx W G (.span K (e '' {j | ¬aux_sym_8865 o i j}))
    obtain ⟨P, T, aux_sym_8061, aux_sym_10039, s⟩ := h_step_1523 L Ω K t x ht hx (X - aux_decl_224 K S)
    obtain ⟨q, R, h1, nR, s'⟩ := h_step_6291 L Ω K t x ht hx K x rfl T aux_sym_10039
    refine ⟨q, h1, fun l Q h_step_46465 s'' => ?_⟩
    have a : aux_sym_6738 L Ω o G e M (X + listSumDef_10 K l) i := (aux_lem_8931 hc i h).mul ((aux_sym_8061.mul nR).mul h_step_46465) fun V hV => by
      have := s V hV
      rw [aux_eq_lem_4440, aux_eq_lem_4440, div_eq_div_iff (aux_ne_zero_lem_924 _ V) (aux_ne_zero_lem_924 _ V)] at this
      rw [aux_lem_32305, s'' V hV, aux_lem_32305, s' V hV, aux_lem_32305, aux_lem_32305, eq_of_finset_lem_273 (aux_sym_8061.mul nR) h_step_46465, eq_of_finset_lem_273 aux_sym_8061 nR, ← mul_assoc,
        ← mul_assoc, this]
      ac_rfl
    have e1 : X + listSumDef_10 K (x :: l) = X + listSumDef_10 K l + aux_decl_224 K ({1, x} : Finset K) := by rw [eq_of_list_lem_84]; abel
    refine ⟨a.mul (finset_lem_56 x) fun V _ => by rw [e1], ?_⟩
    obtain ⟨H, -, n, s⟩ := a
    have := hF.2.2.2.2 _ (s.aux_sym_378.symm.aux_sym_2994 (of_finset_lem_227 n))
    rw [e1, ← add_assoc, map_add, hF.2.2.1]
    linarith
  choose q aux_sym_1323 aux_sym_1492 using one o M hc
  choose q' h_step_14288 h_step_19344 using one o' M' hc'
  obtain ⟨l, h1, h2⟩ := finset_list_mem_lem_2 (L := L) (Sum.elim q q') (by rintro (j | j); exacts [aux_sym_1323 j, h_step_14288 j]) Finset.univ
  have a := fun i => (h2 (.inl i) (Finset.mem_univ _)).elim fun Q h => aux_sym_1492 i l Q h.1 h.2
  have a' := fun i => (h2 (.inr i) (Finset.mem_univ _)).elim fun Q h => h_step_19344 i l Q h.1 h.2
  obtain ⟨H, hH⟩ := finset_exists_lem_19 fun i => (a i).1
  obtain ⟨H', h_step_47210⟩ := finset_exists_lem_19 fun i => (a' i).1
  exact ⟨x :: l, H, H', fun u hu => (List.mem_cons.mp hu).elim
    (fun h => of_alg_hom_lem_141 (F := K) hx rfl u (by simp [h])) (h1 u), hH, h_step_47210, fun i => ⟨(a i).2, (a' i).2⟩⟩

theorem aux_lem_29258 : auxDef_10376 := by
  intro ⟨hC, _⟩ h_step_37631 h_step_51950 L Ω K _ _ _ _ _ t x ht hx B hB W σ _ _ _ o G e M hc o' M' hc' X
  have := hx.closed
  obtain ⟨l, H, H', aux_sym_2765, hH, h_step_47210, hd⟩ := h_step_51950 L Ω K t x ht hx B hB W σ o G e M hc o' M' hc' X
  obtain ⟨F₀, hF, hxF, hS⟩ := h_step_37631 L Ω K t x ht hx (l.toFinset ∪ Finset.univ.biUnion fun i =>
    (H i ∪ H' i).biUnion fun h => Finset.univ.image h)
  obtain ⟨F, _, _, _, _, _, d, d0, hd'⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra Ω F) (_ : Algebra F K)
      (_ : IsScalarTower Ω F K) (_ : AuxNs699 Ω F) (d : K → F), d 0 = 0 ∧ ∀ a ∈ F₀, algebraMap F K (d a) = a :=
    ⟨F₀, _, _, _, inferInstance, hF, fun a => if h : a ∈ F₀ then ⟨a, h⟩ else 0, by simp; rfl, fun a h => by simp [h]⟩
  have hl : ∀ u ∈ l, u ∈ F₀ := fun u hu => hS u (by simp [hu])
  have sp : ∀ V, aux_decl_53 (X + listSumDef_10 K (l.map d)) V = aux_decl_53 (X + listSumDef_10 K l) V := fun V => by
    rw [aux_lem_32305, aux_lem_32305]
    congr 1
    clear hS hd hH h_step_47210 aux_sym_2765
    induction l with
    | nil => rfl
    | cons u l ih =>
      rw [List.map_cons, eq_of_list_lem_84, eq_of_list_lem_84, aux_lem_32305, aux_lem_32305, alg_hom_eq_lem_222, alg_hom_eq_lem_222, hd' u (hl u (by simp)),
        ih fun v aux_sym_6589 => hl v (by simp [aux_sym_6589])]
      rfl
  have key : ∀ (o : aux_sym_1238 σ) M (H : σ → Finset (σ →₀ K)), AuxNs4599 L Ω o G e M (X + listSumDef_10 K l) H →
      (∀ i, ∀ h ∈ H i, ∀ j, h j ∈ F₀) → (∀ i, 0 < B (aux_sym_347 K t) (M i + (X + listSumDef_10 K l))) →
      ∃ H₁ : σ → Finset (σ →₀ F), AuxNs4599 L Ω o G e M (X + listSumDef_10 K (l.map d)) H₁ ∧
        ∀ i, 0 < (aux_sym_3308 Ω ((H₁ i).image (· i))).aux_sym_377 := fun o M H hH hm hd => by
    have n : ∀ i, aux_sym_6166 (((H i).image (Finsupp.mapRange d d0)).image (· i)) := fun i => by
      obtain ⟨_, hs, h0⟩ := (hH i).2.1
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hs
      refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hh), fun e0 => h0 ?_⟩
      rw [← hd' _ (hm i h hh i), show d (h i) = 0 from e0, map_zero]
    have s : ∀ i, aux_sym_7859 L Ω (aux_decl_224 K (((H i).image (Finsupp.mapRange d d0)).image (· i))) (M i + (X + listSumDef_10 K l)) :=
      fun i V hV => by
        rw [← (hH i).2.2 V hV, alg_hom_eq_of_finset_lem_3 (n i), alg_hom_eq_of_finset_lem_3 (hH i).2.1, Finset.sup_image, Finset.sup_image, Finset.sup_image]
        exact Finset.sup_congr rfl fun h hh => congrArg V.valuation (hd' _ (hm i h hh i))
    refine ⟨fun i => (H i).image (Finsupp.mapRange d d0), fun i => ⟨fun w hw => ?_, n i, fun V hV => by
      rw [s i V hV, aux_lem_32305, aux_lem_32305 (M i), sp]⟩, fun i => ?_⟩
    · obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hw
      refine ⟨fun j hj => by simp [((hH i).1 h hh).1 j hj, d0], fun V hV => ?_⟩
      rw [Finsupp.sum_mapRange_index (by simp), sp, Finsupp.sum_congr (g2 := fun j a => algebraMap K K a • e j)
        fun j _ => by rw [hd' _ (hm i h hh j)]; rfl]
      exact ((hH i).1 h hh).2 V hV
    · have f := (hB.aux_sym_5632 F (d x) (hd' x hxF) _ _ (n i).aux_sym_82).fibre
      have p := mul_pos (one_pos.trans_le (aux_lem_386 hC hx (hd' x hxF))) (hd i)
      rw [← (s i).aux_sym_378.right hB, aux_decl_224, f] at p
      exact_mod_cast p
  obtain ⟨H₁, a1, a2⟩ := key o M H hH (fun i h hh j => hS _ (by simp; exact .inr ⟨i, h, .inl hh, j, rfl⟩))
    fun i => (hd i).1
  obtain ⟨H₂, aux_sym_8407, aux_sym_6691⟩ := key o' M' H' h_step_47210 (fun i h hh j => hS _ (by simp; exact .inr ⟨i, h, .inr hh, j, rfl⟩))
    fun i => (hd i).2
  refine ⟨F, _, _, _, inferInstance, inferInstance, d x, l.map d, H₁, H₂, hd' x hxF, fun u hu c e0 => ?_, a1, aux_sym_8407, fun i => ⟨a2 i, aux_sym_6691 i⟩⟩
  obtain ⟨v, aux_sym_6589, rfl⟩ := List.mem_map.mp hu
  exact aux_sym_2765 v aux_sym_6589 c (by rw [← hd' v (hl v aux_sym_6589), e0, ← IsScalarTower.algebraMap_apply])

end aux_sym_5167.AuxNs6225.AuxNs4727
