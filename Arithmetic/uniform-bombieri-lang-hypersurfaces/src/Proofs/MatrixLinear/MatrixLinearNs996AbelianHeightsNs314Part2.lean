import Proofs.MatrixLinear.MatrixLinearNs2412PolynomialRingsNs1660
import Proofs.ArtinGalois.MatrixLinearNs718SumProdMem
set_option autoImplicit false

namespace MatrixLinearNs2160.MatrixLinearNs2412.MatrixLinearNs996
open MatrixLinearNs2160.MatrixLinearNs718 hiding PolynomialRingsNs1660 CoreArithmeticNs2910 PolynomialRingsNs6 ArtinGaloisStruct8 IsArtinGaloisEqPred2076 IsSubmoduleIffPred48 IsFinrankEventuallyPred2 IsMatrixLinearEventuallyPred32 CoreArithmeticNs3170 CoreArithmeticNs1746 IsPolynomialRingsEqPred1216 IsNcardExistsPred28 IsFinrankLogAbsExistsPred PolynomialRingsNs1500 MatrixLinearNs84 IsMatrixLinearExistsPred196 IsMatrixLinearEqPred730 IsMatrixLinearEqPred1170
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open Filter ArtinGaloisNs3042 Submodule ArtinGaloisNs3042.CoreArithmeticNs3364
noncomputable section
section
variable {k R L τ : Type} [Field k] [Field R] [Field L] [Algebra k L] {O : ValuationSubring L} {U U' : Submodule k L}
  {γ γ' : O.ValueGroup}
variable (O) in
def AbelianHeightsNs314 (U : Submodule k L) (γ : O.ValueGroup) : Prop := ∀ g ∈ U, O.valuation g ≤ γ
theorem val_abs_eq_lem_6 (h : Over k O) {s : Set L} (b : ∀ g ∈ s, O.valuation g ≤ γ) : AbelianHeightsNs314 O (span k s) γ := fun g m => by
  induction m using span_induction with
  | mem x hx => exact b x hx
  | zero => simp
  | add x y _ _ a c => exact O.valuation.map_add_le a c
  | smul c x _ a =>
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (h c))).trans a
theorem matrix_linear_eq_lem_13136 [Fintype τ] (h : Over k O) (X : τ → L) : AbelianHeightsNs314 O (span k (Set.range X)) (valDef_34 O X) :=
  val_abs_eq_lem_6 h (Set.forall_mem_range.2 (val_exists_lem_64 O X))
theorem AbelianHeightsNs314.mul (a : AbelianHeightsNs314 O U γ) (b : AbelianHeightsNs314 O U' γ') : AbelianHeightsNs314 O (U * U') (γ * γ') := fun _ m =>
  Submodule.mul_induction_on (C := fun g => O.valuation g ≤ γ * γ') m
    (fun x hx y hy => (map_mul _ _ _).trans_le (mul_le_mul' (a x hx) (b y hy))) fun _ _ => O.valuation.map_add_le
theorem prod_mem_of_submodule_lem (h : Over k O) (s : Finset τ) {U : τ → Submodule k L} {γ : τ → O.ValueGroup} (a : ∀ i, AbelianHeightsNs314 O (U i) (γ i)) :
    AbelianHeightsNs314 O (∏ i ∈ s, U i) (∏ i ∈ s, γ i) := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, one_eq_span]
    exact val_abs_eq_lem_6 h (by simp)
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    exact (a i).mul ih
theorem AbelianHeightsNs314.pow (h : Over k O) (a : AbelianHeightsNs314 O U γ) (j : ℕ) : AbelianHeightsNs314 O (U ^ j) (γ ^ j) := by
  simpa only [Finset.prod_const, Finset.card_range] using prod_mem_of_submodule_lem h (Finset.range j) fun _ => a
theorem submodule_val_prod_le_lem (s : Finset τ) {U : τ → Submodule k L} (a : ∀ i, (U i).FG) : (∏ i ∈ s, U i).FG :=
  Finset.prod_induction _ Submodule.FG (fun _ _ => FG.mul) (by rw [one_eq_span]; exact fg_span_singleton 1) fun i _ => a i
theorem push [Fintype τ] (f : R →+* L) {g : R} {X : τ → R} (h : (O.comap f).valuation g ≤ valDef_34 (O.comap f) X) :
    O.valuation (f g) ≤ valDef_34 O (f ∘ X) := by
  obtain ⟨o, e⟩ := val_abs_eq_lem_8 (O.comap f) X
  rw [e, ValuationSubring.valuation_le_iff] at h
  obtain ⟨c, rfl⟩ := h
  rw [map_mul, map_mul]
  refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 c.2)).trans ?_
  cases o with
  | none => simp
  | some i => exact val_exists_lem_64 O (f ∘ X) i
end

variable {ν : MatrixLinearNs1586} {Ω Y R L : Type} [Field Ω] [Field Y] [Field R] [Field L] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R] [Algebra Ω L]
  {S : ArtinGaloisNs818 ν Ω Y R} {m l : ℕ} (ι : Fin m → R →ₐ[Ω] L) {O : ValuationSubring L}
section
variable {k : Type} [Field k] [Algebra k L]
omit [Field Y] [Algebra Ω Y] [Algebra Y R] in
theorem val_prod_le_lem_2 (X : Fin l → R) (j j' : ℕ) : (S.G ι k X j j').FG :=
  ((fg_span ((Set.finite_range _).insert _)).pow _).mul (submodule_val_prod_le_lem _ fun _ => (fg_span (Set.finite_range _)).pow _)
omit [Field Y] [Algebra Ω Y] [Algebra Y R] in
theorem prod_prop_of_val_lem (h : Over k O) (X : Fin l → R) (j j' : ℕ) {β : O.ValueGroup} (h1 : 1 ≤ β)
    (ht : ∀ i, O.valuation (algebraMap Ω L (S.t i)) ≤ β) : AbelianHeightsNs314 O (S.G ι k X j j') (β ^ j * ∏ i, valDef_34 O (ι i ∘ X) ^ j') :=
  ((val_abs_eq_lem_6 h (Set.forall_mem_insert.2 ⟨(map_one _).trans_le h1, Set.forall_mem_range.2 ht⟩)).pow h j).mul
    (prod_mem_of_submodule_lem h _ fun _ => (matrix_linear_eq_lem_13136 h _).pow h j')
end
omit [Field Y] [Algebra Ω Y] [Algebra Y R] in
theorem abs_mem_lem_200 : ∀ n a, (S.E n a).FG
  | 0, _ => (fg_span (Set.finite_range _)).pow _
  | n + 1, _ => ((fg_span (Set.finite_range _)).pow _).sup ((abs_mem_lem_200 n _).map _)

variable [Algebra 𝕜 Ω] [Algebra 𝕜 Y] [Algebra 𝕜 R] [Algebra 𝕜 L] [IsScalarTower 𝕜 Ω L] {u : Fin ν.q ⊕ Fin m × Fin ν.κ → L}
  {D : Fin ν.q ⊕ Fin m × Fin ν.κ → Derivation 𝕜 L L} {i : Fin ν.q ⊕ Fin m × Fin ν.κ}
theorem matrix_linear_eq_lem_4860 (h : S.ConvexMeasureSitesNs2 𝕜) (o : Over 𝕜 O) (j : Fin m) : Over 𝕜 (O.comap (ι j : R →+* L)) := fun c =>
  have := h.absDef_436
  ValuationSubring.mem_comap.2 ((congrArg (· ∈ O) (((ι j).restrictScalars 𝕜).commutes c)).mpr (o c))
theorem val_le_lem_122 (h : S.ConvexMeasureSitesNs2 𝕜) (o : Over 𝕜 O) (j : Fin m) {g : R} (mem : g ∈ insert 1 (Set.range (algebraMap Y R ∘ S.y))) :
    O.valuation (ι j g) ≤ valDef_34 O (ι j ∘ S.x) :=
  push (ι j : R →+* L) (matrix_linear_eq_lem_13136 (matrix_linear_eq_lem_4860 ι h o j) S.x g (h.lin mem))
theorem matrix_linear_le_lem_14 (h : S.ConvexMeasureSitesNs2 𝕜) (o : Over 𝕜 O) (j : Fin m) : 1 ≤ valDef_34 O (ι j ∘ S.x) := by
  simpa using val_le_lem_122 ι h o j (.inl rfl)
theorem val_prod_lt_lem_2 (matrix_linear_eq_lem_8048 : MatrixLinearNs84 𝕜) (h : S.ConvexMeasureSitesNs2 𝕜) (fr : MatrixLinearNs718 (k := 𝕜) u D) (val_iff_lem_160 : CoreArithmeticNs1746 𝕜 O u i) (ht : ∀ j, algebraMap Ω L (S.t j) ∈ O) :
    O.valuation (matrix_linear_eq_lem_128 D (S.Z ι) * u i) < (∏ j, valDef_34 O (ι j ∘ S.x)) ^ (ν.κ + 1) := by
  have hy : ∀ j k, O.valuation (S.Z ι (.inr (j, k))) ≤ valDef_34 O (ι j ∘ S.x) := fun j k => val_le_lem_122 ι h val_iff_lem_160.1 j (.inr ⟨k, rfl⟩)
  obtain ⟨a, b⟩ := matrix_linear_eq_lem_8048 L _ O u (S.Z ι) i D fr val_iff_lem_160
  rcases (Finset.one_le_prod' fun j (_ : j ∈ Finset.univ) => matrix_linear_le_lem_14 ι h val_iff_lem_160.1 j).eq_or_lt with e | e
  · rw [← e, one_pow]
    refine b ?_
    rintro (j | ⟨j, k⟩)
    exacts [ht j, (O.valuation_le_one_iff _).1 ((hy j k).trans
      ((Finset.single_le_prod' (fun j _ => matrix_linear_le_lem_14 ι h val_iff_lem_160.1 j) (Finset.mem_univ j)).trans e.ge))]
  · refine (a.trans ?_).trans_lt (pow_lt_pow_right₀ e (lt_add_one _))
    rw [Fintype.prod_sum_type, Fintype.prod_prod_type, ← Finset.prod_pow]
    refine (mul_le_of_le_one_left' (Finset.prod_le_one' fun j _ => (O.valuation_le_one_iff _).2 (ht j))).trans
      (Finset.prod_le_prod' fun j _ => ?_)
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.prod_le_pow_card Finset.univ _ _ fun k _ => hy j k
theorem det_sum_eq_of_matrix_lem (matrix_linear_eq_lem_8048 : MatrixLinearNs84 𝕜) (h : S.ConvexMeasureSitesNs2 𝕜) (fr : MatrixLinearNs718 (k := 𝕜) u D) (val_iff_lem_160 : CoreArithmeticNs1746 𝕜 O u i) {X : Fin l → R} {s l' a : ℕ} {b : Fin l' → Ω} (hs : 0 < s)
    (hb : Set.range S.t ⊆ Set.range b)
    (matrix_linear_eq_of_mvpoly_poly_lem_274 : ∀ O : ValuationSubring R, Over 𝕜 O → (∀ j, algebraMap Ω R (b j) ∈ O) → valDef_34 O S.x ^ s ≤ valDef_34 O X) {w : L}
    (e : O.valuation w = max 1 (valDef_34 O (algebraMap Ω L ∘ b)) ^ ((ν.q + 1) * s) * ∏ j, valDef_34 O (ι j ∘ X) ^ a)
    {I : Finset ℕ} (hI : ∀ r ∈ I, ν.κ + 1 ≤ a * r) :
    w ≠ 0 ∧ ((∀ g ∈ S.G ι 𝕜 X (ν.q * s) a, O.valuation g < O.valuation w) ∨
      ((∀ g ∈ S.G ι 𝕜 X (ν.q * s) a, O.valuation g ≤ O.valuation w) ∧ ∀ r ∈ I, ∀ η ∈ S.G ι 𝕜 S.x (ν.q * r) (a * r - (ν.κ + 1)),
        O.valuation (η * matrix_linear_eq_lem_128 D (S.Z ι) * u i) ^ s < O.valuation w ^ r)) := by
  obtain ⟨k, hk⟩ : ∃ k, X k ≠ 0 := by
    by_contra! z
    have a1 : 1 ≤ valDef_34 ⊤ S.x := (map_one _).ge.trans (matrix_linear_eq_lem_13136 (k := 𝕜) (O := ⊤) (fun _ => trivial) S.x 1 (h.lin (.inl rfl)))
    have a2 : valDef_34 ⊤ X ≤ 0 := Finset.sup_le fun k _ => by simp [z]
    exact (((one_le_pow_of_one_le' a1 s).trans (matrix_linear_eq_of_mvpoly_poly_lem_274 ⊤ (fun _ => trivial) fun _ => trivial)).trans a2).not_gt zero_lt_one
  have p0 : 0 < ∏ j, valDef_34 O (ι j ∘ X) ^ a := zero_lt_iff.2 (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _
    (((O.valuation.pos_iff.2 ((map_ne_zero (ι j)).2 hk)).trans_le (val_exists_lem_64 O (ι j ∘ X) k)).ne'))
  have ht : ∀ j, O.valuation (algebraMap Ω L (S.t j)) ≤ max 1 (valDef_34 O (algebraMap Ω L ∘ b)) := fun j => by
    obtain ⟨j', e⟩ := hb ⟨j, rfl⟩
    exact e ▸ (val_exists_lem_64 O (algebraMap Ω L ∘ b) j').trans (le_max_right _ _)
  have hG := prod_prop_of_val_lem (S := S) ι val_iff_lem_160.1 X (ν.q * s) a (le_max_left _ _) ht
  refine ⟨O.valuation.pos_iff.1 (e ▸ mul_pos (pow_pos (zero_lt_one.trans_le (le_max_left _ _)) _) p0), ?_⟩
  rcases (le_max_left 1 (valDef_34 O (algebraMap Ω L ∘ b))).eq_or_lt with β | β
  · have hbO : ∀ j, algebraMap Ω L (b j) ∈ O := fun j => (O.valuation_le_one_iff _).1
      ((val_exists_lem_64 O (algebraMap Ω L ∘ b) j).trans ((le_max_right _ _).trans β.ge))
    rw [← β] at e ht hG
    rw [one_pow, one_mul] at e hG
    refine .inr ⟨e ▸ hG, fun r hr η hη => ?_⟩
    have a1 := prod_prop_of_val_lem (S := S) ι val_iff_lem_160.1 S.x _ _ le_rfl ht η hη
    have a2 := val_prod_lt_lem_2 ι matrix_linear_eq_lem_8048 h fr val_iff_lem_160 fun j => (O.valuation_le_one_iff _).1 (ht j)
    have a3 : ∀ j, valDef_34 O (ι j ∘ S.x) ^ s ≤ valDef_34 O (ι j ∘ X) := fun j => artin_galois_le_of_val_lem_2 O _ (· ^ s) (zero_pow hs.ne') fun k => by
      have := push (O := O) (ι j : R →+* L) (g := S.x k ^ s) (((map_pow _ _ _).trans_le (pow_le_pow_left' (val_exists_lem_64 _ S.x k) s)).trans
        (matrix_linear_eq_of_mvpoly_poly_lem_274 _ (matrix_linear_eq_lem_4860 ι h val_iff_lem_160.1 j) fun j' => ValuationSubring.mem_comap.2 (((ι j).commutes (b j')).symm ▸ hbO j')))
      rwa [map_pow, map_pow] at this
    have polynomial_rings_le_lem_1128 : 0 < ∏ j, valDef_34 O (ι j ∘ S.x) := zero_lt_one.trans_le (Finset.one_le_prod' fun j _ => matrix_linear_le_lem_14 ι h val_iff_lem_160.1 j)
    rw [one_pow, one_mul, Finset.prod_pow] at a1
    have polynomial_rings_le_lem_1056 : O.valuation (η * matrix_linear_eq_lem_128 D (S.Z ι) * u i) < (∏ j, valDef_34 O (ι j ∘ S.x)) ^ (a * r) := by
      rw [mul_assoc, map_mul, ← Nat.sub_add_cancel (hI r hr), pow_add]
      exact (mul_le_mul_left a1 _).trans_lt (mul_lt_mul_of_pos_left a2 (pow_pos polynomial_rings_le_lem_1128 _))
    refine (pow_lt_pow_left₀ polynomial_rings_le_lem_1056 zero_le' hs.ne').trans_le ?_
    rw [e, Finset.prod_pow, ← pow_mul _ a r, pow_right_comm, ← Finset.prod_pow _ s]
    exact pow_le_pow_left' (Finset.prod_le_prod' fun j _ => a3 j) _
  · exact .inl fun g hg => (hG g hg).trans_lt (e ▸ mul_lt_mul_of_pos_right
      (pow_lt_pow_right₀ β (Nat.mul_lt_mul_of_pos_right (lt_add_one _) hs)) p0)

end
end MatrixLinearNs2160.MatrixLinearNs2412.MatrixLinearNs996
