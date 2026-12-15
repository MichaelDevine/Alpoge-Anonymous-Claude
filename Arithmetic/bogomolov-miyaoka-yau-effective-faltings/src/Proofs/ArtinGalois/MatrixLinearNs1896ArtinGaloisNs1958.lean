import Proofs.ArtinGalois.MatrixLinearNs1896ArtinGaloisPred58
import Proofs.ArtinGalois.MatrixLinearNs1896DegreeConvexMeasureEq

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section

variable {L Ω K W σ : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] [AddCommGroup W] [Module K W]
  [IsAlgClosed K] {o : artinGaloisDef_192 σ} {G : Finset W} {e : Basis σ K W} {M : σ → ArtinGaloisNs28 K} {E E' : ArtinGaloisNs28 K} {i : σ}

variable (L Ω o G e M E i) in
def ArtinGaloisNs1958 : Prop := ∃ H : Finset W, (∀ h ∈ H, (∀ j, ArtinGaloisNormNs2 o i j → e.repr h j = 0) ∧ ∀ V, Over L Ω V →
  h ∈ convex_measure_mem_lem_12 V (matrix_linear_le_lem_4 E V) (G : Set W)) ∧ ArtinGaloisMemNs (H.image (e.repr · i)) ∧ CombinatoricsGraphNs772 L Ω (core_arithmetic_eq_lem_154 K (H.image (e.repr · i))) (M i + E)

theorem ArtinGaloisNs1958.mul (h : ArtinGaloisNs1958 L Ω o G e M E i) {R : Finset K} (nR : ArtinGaloisMemNs R) (s : CombinatoricsGraphNs772 L Ω E' (E + core_arithmetic_eq_lem_154 K R)) :
    ArtinGaloisNs1958 L Ω o G e M E' i := by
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
    refine ⟨fun j hj => by simp [(h1 h hh).1 j hj], fun V hV => witt_subspace_iff_lem_2 r ?_ ((h1 h hh).2 V hV)⟩
    rw [s V hV, core_arithmetic_le_lem_6606, mul_comm]
    exact mul_le_mul' le_rfl (val_le_lem_96 nR V hr)
  · rw [e1, artin_galois_eq_lem_6750 nR h2, h3 V hV, core_arithmetic_le_lem_6606, core_arithmetic_le_lem_6606, s V hV, core_arithmetic_le_lem_6606, mul_comm, mul_assoc]

theorem combinatorics_graph_eq_lem_1590 (hc : Chain2 L Ω o G e M) (i : σ) {G' : Finset W} {S : Finset K} (h : ∀ V γ w, w ∈ convex_measure_mem_lem_12 V γ (G' : Set W) ↔
    w ∈ Submodule.span K (e '' {j | ¬ArtinGaloisNormNs2 o i j}) ∧ w ∈ convex_measure_mem_lem_12 V (γ * matrix_linear_le_lem_4 (core_arithmetic_eq_lem_154 K S) V) (G : Set W)) :
    ArtinGaloisNs1958 L Ω o G e M (core_arithmetic_eq_lem_154 K S) i := by
  have h1 : ∀ g ∈ G', (∀ j, ArtinGaloisNormNs2 o i j → e.repr g j = 0) ∧ ∀ V, g ∈ convex_measure_mem_lem_12 V (matrix_linear_le_lem_4 (core_arithmetic_eq_lem_154 K S) V) (G : Set W) := fun g hg =>
    ⟨fun j hj => by
      by_contra hn
      exact e.mem_span_image.mp ((h ⊤ 1 g).mp (artin_galois_mem_lem_82 hg)).1 (Finsupp.mem_support_iff.mpr hn) hj,
    fun V => by simpa using ((h V 1 g).mp (artin_galois_mem_lem_82 hg)).2⟩
  have ge : ∀ V, Over L Ω V → ∀ γ, (∀ g ∈ G', V.valuation (e.repr g i) ≤ γ) → matrix_linear_le_lem_4 (M i + core_arithmetic_eq_lem_154 K S) V ≤ γ := by
    intro V hV γ hγ
    obtain ⟨a, -, ha⟩ := val_ne_zero_lem_98 (M i) V
    obtain ⟨u, -, hu⟩ := val_ne_zero_lem_98 (core_arithmetic_eq_lem_154 K S) V
    obtain ⟨z, hz, hm⟩ := ((hc i).2 V hV a).mpr ha.le
    have z0 : e.repr z i = 0 := by
      by_contra hn
      exact ArtinGaloisNormNs2.artin_galois_eq_lem_70 o i (e.mem_span_image.mp hz (Finsupp.mem_support_iff.mpr hn))
    have := (h V 1 (u • (a • e i + z))).mpr ⟨Submodule.smul_mem _ _ (add_mem (Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, ArtinGaloisNormNs2.artin_galois_eq_lem_70 o i, rfl⟩)) (Submodule.span_mono (Set.image_mono fun j hj h' =>
        ArtinGaloisNormNs2.artin_galois_eq_lem_70 o i (ArtinGaloisNormNs2.trans h' hj)) hz)), witt_subspace_iff_lem_2 u (by simp [hu]) hm⟩
    have := val_le_lem (γ' := γ) (by rintro _ ⟨g, hg, rfl⟩; exact hγ g hg) (polynomial_rings_iff_lem_6 (e.coord i) this)
    rw [core_arithmetic_le_lem_6606, ← ha, ← hu, mul_comm]
    simpa [z0] using this
  have n : ArtinGaloisMemNs (G'.image (e.repr · i)) := by
    by_contra hn
    refine (artin_galois_lt_lem_786 _ _).not_ge (ge ⊤ artin_galois_eq_lem_1272 0 fun g hg => ?_)
    by_contra h0
    exact hn ⟨_, Finset.mem_image_of_mem _ hg, fun e0 => h0 (by simp [e0])⟩
  refine ⟨G', fun g hg => ⟨(h1 g hg).1, fun V _ => (h1 g hg).2 V⟩, n, fun V hV => le_antisymm ?_
    (ge V hV _ fun g hg => val_le_lem_96 n V (Finset.mem_image_of_mem _ hg))⟩
  obtain ⟨s, hs, sum_eq_lem_1098⟩ := val_exists_lem_178 (K := K) n V
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨u, u0, hu⟩ := val_ne_zero_lem_98 (core_arithmetic_eq_lem_154 K S) V
  have := ((hc i).2 V hV (u⁻¹ * e.repr g i)).mp ⟨u⁻¹ • (g - e.repr g i • e i), Submodule.smul_mem _ _
    (e.mem_span_image.mpr fun j hj => ?_), ?_⟩
  · rw [← sum_eq_lem_1098, core_arithmetic_le_lem_6606, ← hu, mul_comm]
    rwa [map_mul, map_inv₀, inv_mul_le_iff₀ (hu ▸ artin_galois_lt_lem_786 _ V)] at this
  · have hj := Finsupp.mem_support_iff.mp hj
    have ne : j ≠ i := by rintro rfl; simp at hj
    refine (ArtinGaloisNormNs2.matrix_linear_eq_lem_60 o ne).resolve_right fun hb => hj ?_
    simp [(h1 g hg).1 j hb, ne]
  · rw [mul_smul, ← smul_add, add_sub_cancel]
    exact witt_subspace_iff_lem_2 _ (by rw [map_inv₀, hu, inv_mul_cancel₀ (artin_galois_ne_zero_lem_692 _ V)]) ((h1 g hg).2 V)

omit [IsAlgClosed K] in
theorem artin_galois_eq_lem_9112 (h : ∀ i, ArtinGaloisNs1958 L Ω o G e M E i) : ∃ H : σ → Finset (σ →₀ K), ArtinGaloisNs2124 L Ω o G e M E H := by
  choose H h1 h2 using h
  refine ⟨fun i => (H i).image e.repr, fun i => ⟨fun w hw => ?_, by rw [Finset.image_image]; exact h2 i⟩⟩
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hw
  refine ⟨(h1 i g hg).1, fun V hV => ?_⟩
  have : (e.repr g).sum (fun j a => algebraMap K K a • e j) = g := e.linearCombination_repr g
  rw [this]
  exact (h1 i g hg).2 V hV

theorem artin_galois_prop_lem_442 {J : Type} (q : J → List K) (h : ∀ j, PolynomialRingsNs910 Ω (q j)) (s : Finset J) : ∃ l : List K, PolynomialRingsNs910 Ω l ∧
    ∀ j ∈ s, ∃ Q : Finset K, ArtinGaloisMemNs Q ∧ CombinatoricsGraphNs772 L Ω (artinGaloisDef_1180 K l) (artinGaloisDef_1180 K (q j) + core_arithmetic_eq_lem_154 K Q) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp [PolynomialRingsNs910], by simp⟩
  | insert k s _ ih =>
    obtain ⟨l, h1, h2⟩ := ih
    refine ⟨q k ++ l, fun u hu => (List.mem_append.mp hu).elim (h k u) (h1 u), fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · obtain ⟨Q, n, s⟩ := abs_eq_lem_884 (L := L) (Ω := Ω) (K := K) l
      exact ⟨Q, n, fun V hV => by rw [artin_galois_eq_lem_8302, core_arithmetic_le_lem_6606, core_arithmetic_le_lem_6606, s V hV]⟩
    · obtain ⟨Q, n, s⟩ := abs_eq_lem_884 (L := L) (Ω := Ω) (K := K) (q k)
      obtain ⟨Q', n', s'⟩ := h2 j hj
      exact ⟨Q * Q', n.mul n', fun V hV => by
        rw [artin_galois_eq_lem_8302, core_arithmetic_le_lem_6606, core_arithmetic_le_lem_6606, s V hV, s' V hV, core_arithmetic_le_lem_6606, artin_galois_eq_lem_6750 n n', mul_left_comm]⟩

end

theorem artin_galois_eq_lem_1790 : ArtinGaloisNs1700 := by
  intro formHeight h_step_hyp_7180 h_eq_hyp_244 hSub L Ω K _ _ _ _ _ t x ht hx B hB W σ _ _ _ o G e M hc o' M' hc' X
  have := hx.closed
  have := Module.Finite.of_basis e
  have hF := formHeight L Ω K t x ht hx B hB
  have one : ∀ (o : artinGaloisDef_192 σ) M, Chain2 L Ω o G e M → ∀ i, ∃ q : List K, PolynomialRingsNs910 Ω q ∧ ∀ (l : List K) (Q : Finset K), ArtinGaloisMemNs Q →
      CombinatoricsGraphNs772 L Ω (artinGaloisDef_1180 K l) (artinGaloisDef_1180 K q + core_arithmetic_eq_lem_154 K Q) → ArtinGaloisNs1958 L Ω o G e M (X + artinGaloisDef_1180 K (x :: l)) i ∧
        0 < B (convex_measure_eq_lem_120 K t) (M i + (X + artinGaloisDef_1180 K (x :: l))) := fun o M hc i => by
    obtain ⟨G', S, -, h⟩ := hSub L Ω K t x ht hx W G (.span K (e '' {j | ¬ArtinGaloisNormNs2 o i j}))
    obtain ⟨P, T, IsPrimeCardLePred, matrix_linear_mem_lem_2576, s⟩ := h_eq_hyp_244 L Ω K t x ht hx (X - core_arithmetic_eq_lem_154 K S)
    obtain ⟨q, R, h1, nR, s'⟩ := h_step_hyp_7180 L Ω K t x ht hx K x rfl T matrix_linear_mem_lem_2576
    refine ⟨q, h1, fun l Q h_eq_hyp_8096 s'' => ?_⟩
    have a : ArtinGaloisNs1958 L Ω o G e M (X + artinGaloisDef_1180 K l) i := (combinatorics_graph_eq_lem_1590 hc i h).mul ((IsPrimeCardLePred.mul nR).mul h_eq_hyp_8096) fun V hV => by
      have := s V hV
      rw [artin_galois_eq_lem_2674, artin_galois_eq_lem_2674, div_eq_div_iff (artin_galois_ne_zero_lem_692 _ V) (artin_galois_ne_zero_lem_692 _ V)] at this
      rw [core_arithmetic_le_lem_6606, s'' V hV, core_arithmetic_le_lem_6606, s' V hV, core_arithmetic_le_lem_6606, core_arithmetic_le_lem_6606, artin_galois_eq_lem_6750 (IsPrimeCardLePred.mul nR) h_eq_hyp_8096, artin_galois_eq_lem_6750 IsPrimeCardLePred nR, ← mul_assoc,
        ← mul_assoc, this]
      ac_rfl
    have e1 : X + artinGaloisDef_1180 K (x :: l) = X + artinGaloisDef_1180 K l + core_arithmetic_eq_lem_154 K ({1, x} : Finset K) := by rw [artin_galois_eq_lem_5406]; abel
    refine ⟨a.mul (artin_galois_eq_lem_5944 x) fun V _ => by rw [e1], ?_⟩
    obtain ⟨H, -, n, s⟩ := a
    have := hF.2.2.2.2 _ (s.matrix_linear_prop_of_mvpoly_poly_lem_16.symm.artin_galois_eq_lem_2630 (artin_galois_eq_lem_6234 n))
    rw [e1, ← add_assoc, map_add, hF.2.2.1]
    linarith
  choose q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 using one o M hc
  choose q' h_step_hyp_16214 h_step_hyp_21878 using one o' M' hc'
  obtain ⟨l, h1, h2⟩ := artin_galois_prop_lem_442 (L := L) (Sum.elim q q') (by rintro (j | j); exacts [witt_subspace_eq_lem_336 j, h_step_hyp_16214 j]) Finset.univ
  have a := fun i => (h2 (.inl i) (Finset.mem_univ _)).elim fun Q h => core_arithmetic_exists_lem_182 i l Q h.1 h.2
  have a' := fun i => (h2 (.inr i) (Finset.mem_univ _)).elim fun Q h => h_step_hyp_21878 i l Q h.1 h.2
  obtain ⟨H, hH⟩ := artin_galois_eq_lem_9112 fun i => (a i).1
  obtain ⟨H', h_lt_hyp_1960⟩ := artin_galois_eq_lem_9112 fun i => (a' i).1
  exact ⟨x :: l, H, H', fun u hu => (List.mem_cons.mp hu).elim
    (fun h => finrank_le_lem_198 (F := K) hx rfl u (by simp [h])) (h1 u), hH, h_lt_hyp_1960, fun i => ⟨(a i).2, (a' i).2⟩⟩

theorem artin_galois_eq_lem_9244 : IsArtinGaloisEqPred1624 := by
  intro ⟨hC, _⟩ h_step_hyp_42626 h_step_hyp_58680 L Ω K _ _ _ _ _ t x ht hx B hB W σ _ _ _ o G e M hc o' M' hc' X
  have := hx.closed
  obtain ⟨l, H, H', artin_galois_le_lem_818, hH, h_lt_hyp_1960, hd⟩ := h_step_hyp_58680 L Ω K t x ht hx B hB W σ o G e M hc o' M' hc' X
  obtain ⟨F₀, hF, hxF, hS⟩ := h_step_hyp_42626 L Ω K t x ht hx (l.toFinset ∪ Finset.univ.biUnion fun i =>
    (H i ∪ H' i).biUnion fun h => Finset.univ.image h)
  obtain ⟨F, _, _, _, _, _, d, d0, hd'⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra Ω F) (_ : Algebra F K)
      (_ : IsScalarTower Ω F K) (_ : MatrixLinearNs232 Ω F) (d : K → F), d 0 = 0 ∧ ∀ a ∈ F₀, algebraMap F K (d a) = a :=
    ⟨F₀, _, _, _, inferInstance, hF, fun a => if h : a ∈ F₀ then ⟨a, h⟩ else 0, by simp; rfl, fun a h => by simp [h]⟩
  have hl : ∀ u ∈ l, u ∈ F₀ := fun u hu => hS u (by simp [hu])
  have sp : ∀ V, matrix_linear_le_lem_4 (X + artinGaloisDef_1180 K (l.map d)) V = matrix_linear_le_lem_4 (X + artinGaloisDef_1180 K l) V := fun V => by
    rw [core_arithmetic_le_lem_6606, core_arithmetic_le_lem_6606]
    congr 1
    clear hS hd hH h_lt_hyp_1960 artin_galois_le_lem_818
    induction l with
    | nil => rfl
    | cons u l ih =>
      rw [List.map_cons, artin_galois_eq_lem_5406, artin_galois_eq_lem_5406, core_arithmetic_le_lem_6606, core_arithmetic_le_lem_6606, val_eq_lem_262, val_eq_lem_262, hd' u (hl u (by simp)),
        ih fun v core_arithmetic_eq_lem_15176 => hl v (by simp [core_arithmetic_eq_lem_15176])]
      rfl
  have key : ∀ (o : artinGaloisDef_192 σ) M (H : σ → Finset (σ →₀ K)), ArtinGaloisNs2124 L Ω o G e M (X + artinGaloisDef_1180 K l) H →
      (∀ i, ∀ h ∈ H i, ∀ j, h j ∈ F₀) → (∀ i, 0 < B (convex_measure_eq_lem_120 K t) (M i + (X + artinGaloisDef_1180 K l))) →
      ∃ H₁ : σ → Finset (σ →₀ F), ArtinGaloisNs2124 L Ω o G e M (X + artinGaloisDef_1180 K (l.map d)) H₁ ∧
        ∀ i, 0 < (val_iff_lem_160 Ω ((H₁ i).image (· i))).deg_ne_lem := fun o M H hH hm hd => by
    have n : ∀ i, ArtinGaloisMemNs (((H i).image (Finsupp.mapRange d d0)).image (· i)) := fun i => by
      obtain ⟨_, hs, h0⟩ := (hH i).2.1
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hs
      refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hh), fun e0 => h0 ?_⟩
      rw [← hd' _ (hm i h hh i), show d (h i) = 0 from e0, map_zero]
    have s : ∀ i, CombinatoricsGraphNs772 L Ω (core_arithmetic_eq_lem_154 K (((H i).image (Finsupp.mapRange d d0)).image (· i))) (M i + (X + artinGaloisDef_1180 K l)) :=
      fun i V hV => by
        rw [← (hH i).2.2 V hV, val_eq_lem_230 (n i), val_eq_lem_230 (hH i).2.1, Finset.sup_image, Finset.sup_image, Finset.sup_image]
        exact Finset.sup_congr rfl fun h hh => congrArg V.valuation (hd' _ (hm i h hh i))
    refine ⟨fun i => (H i).image (Finsupp.mapRange d d0), fun i => ⟨fun w hw => ?_, n i, fun V hV => by
      rw [s i V hV, core_arithmetic_le_lem_6606, core_arithmetic_le_lem_6606 (M i), sp]⟩, fun i => ?_⟩
    · obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hw
      refine ⟨fun j hj => by simp [((hH i).1 h hh).1 j hj, d0], fun V hV => ?_⟩
      rw [Finsupp.sum_mapRange_index (by simp), sp, Finsupp.sum_congr (g2 := fun j a => algebraMap K K a • e j)
        fun j _ => by rw [hd' _ (hm i h hh j)]; rfl]
      exact ((hH i).1 h hh).2 V hV
    · have f := (hB.polynomial_rings_mem_of_has_deriv_deriv_lem F (d x) (hd' x hxF) _ _ (n i).matrix_linear_ne_zero_of_matrix_lem_2).fibre
      have p := mul_pos (one_pos.trans_le (matrix_linear_lt_lem_2 hC hx (hd' x hxF))) (hd i)
      rw [← (s i).matrix_linear_prop_of_mvpoly_poly_lem_16.right hB, core_arithmetic_eq_lem_154, f] at p
      exact_mod_cast p
  obtain ⟨H₁, a1, a2⟩ := key o M H hH (fun i h hh j => hS _ (by simp; exact .inr ⟨i, h, .inl hh, j, rfl⟩))
    fun i => (hd i).1
  obtain ⟨H₂, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := key o' M' H' h_lt_hyp_1960 (fun i h hh j => hS _ (by simp; exact .inr ⟨i, h, .inr hh, j, rfl⟩))
    fun i => (hd i).2
  refine ⟨F, _, _, _, inferInstance, inferInstance, d x, l.map d, H₁, H₂, hd' x hxF, fun u hu c e0 => ?_, a1, mvpoly_poly_eq_lem_1986, fun i => ⟨a2 i, polynomial_rings_eq_lem_4406 i⟩⟩
  obtain ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ := List.mem_map.mp hu
  exact artin_galois_le_lem_818 v core_arithmetic_eq_lem_15176 c (by rw [← hd' v (hl v core_arithmetic_eq_lem_15176), e0, ← IsScalarTower.algebraMap_apply])

end Arithmetic2.Parshin.MatrixLinearNs1896
