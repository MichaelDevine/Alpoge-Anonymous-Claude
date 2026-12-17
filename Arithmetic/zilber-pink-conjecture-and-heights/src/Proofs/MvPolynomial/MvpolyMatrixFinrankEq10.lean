import Proofs.MvPolynomial.MvpolyPolyMatrixEq74

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832
open Matrix Complex aux_sym_9078 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

theorem of_complex_lem_13 (hR : aux_sym_8642) {n : ℕ} {κ : Fin n → ℂ} (h : AlgebraicIndependent ℚ κ) :
    aux_sym_332 F.aux_sym_4014 (fun o : Option (Fin n) => o.elim 1 κ) = n := by
  have aux_sym_3129 : (fun o : Option (Fin n) => o.elim 1 κ) ≠ 0 := fun e => one_ne_zero (congrFun e none)
  have f := (hR _ _ F.aux_sym_4014 _ _ aux_sym_3129 aux_sym_3129).1 none one_ne_zero
  refine le_antisymm ?_ ((f n).2 ⟨some, ?_⟩)
  · by_contra hn
    obtain ⟨j, hj⟩ := (f (n + 1)).1 (by omega)
    have aux_sym_7635 : Function.Injective j := fun a b e => hj.injective (by simp only [e])
    obtain ⟨i, hi⟩ := ((Fintype.bijective_iff_injective_and_card j).2 ⟨aux_sym_7635, by simp⟩).2 none
    exact hj.transcendental i (by simp only [hi, Option.elim, div_one]; exact isAlgebraic_one)
  · have : AlgebraicIndependent F.aux_sym_4014 κ := h.algebraicClosure
    simpa using this

theorem aux_lem_29529 (G : AuxStruct184) (l : aux_sym_3875) (k : aux_sym_6675) (b : aux_sym_10213) : auxDef_4593 := by
  intro g
  refine AuxNs1460.mono (b.fld_134 g) ?_
  rintro M hM ⟨c, 𝒯, hg⟩ r 𝔲 D n h_step_2034 D' κ hu aux_sym_5336 K w aux_sym_5555 aux_sym_9236 aux_sym_4183 hw
  choose ρ hρ using aux_eq_lem_2464 (r := r) (n := n)
  choose ι h_step_47526 ι2 using aux_lem_26423 (r := r) n
  have tm : ∀ (E : Subfield ℂ), (∀ j, κ j ∈ E) → ∀ (k : ℕ) (o : aux_sym_6554 (r + n)),
      ∏ j, ex ((aux_sym_317 o (Fin.natAdd r j) : ℂ) * (w k j * aux_sym_317 o (Fin.natAdd r j)) / 2) ∈ E := fun E hE k o =>
    prod_mem fun j _ => by
      rcases aux_sym_3385 o (Fin.natAdd r j) with h | h
      · simp [h, ex]
      · simp only [h, Rat.cast_one, one_mul, mul_one, hw]; exact add_mem (hE j) (natCast_mem E k)
  have aux_sym_4537 : ∀ T ∈ aux_sym_10858 g r, ∀ w : Fin n → ℂ, aux_sym_240 T w ∈ aux_sym_10858 g (r + n) := fun T hT w =>
    (aux_eq_lem_15862 l (aux_eq_lem_4228 l (aux_decl_271 r n) hT).1 (isSymm_diagonal _)).1
  refine ⟨fun k => ⟨fun i => (ρ i.1, i.2), _, fun i => tm K aux_sym_9236 k i.1, fun T hT => ⟨aux_sym_4537 T hT _, fun i =>
    complex_prod_eq_lem_9 l b.hB1 hT (w k) (hρ i.1) i.2⟩⟩, fun T hT => ?_⟩
  let E : Fin n → AuxNs4330 (r + n) ℚ := fun j => single (Fin.natAdd r j) (Fin.natAdd r j) 1
  have aux_sym_6275 : ∀ w : Fin n → ℂ, diagonal (Fin.addCases (fun _ => 0) w) = ∑ j, w j • aux_sym_267 (aux_sym_4062 (E j)) := fun w => by
    ext a a'
    simp only [E, aux_sym_267, aux_sym_4062, Matrix.sum_apply, Matrix.smul_apply, map_apply, single_apply, diagonal_apply, smul_eq_mul]
    induction a using Fin.addCases with
    | left a => simp [(aux_ne_lem_95 _ _).symm]
    | right a =>
      rw [Finset.sum_eq_single a (fun j _ h => by simp [h]) (by simp)]
      by_cases h : Fin.natAdd r a = a'
      · subst h; simp
      · simp [h]
  have aux_sym_9634 : Module.finrank ℚ (Submodule.span ℚ (Set.range E)) = n := by
    rw [finrank_span_eq_card, Fintype.card_fin]
    refine Fintype.linearIndependent_iff.2 fun a e i => ?_
    have := congrFun (congrFun e (Fin.natAdd r i)) (Fin.natAdd r i)
    simpa [E, Matrix.sum_apply, single_apply] using this
  have aux_sym_4639 : ∀ S ∈ Submodule.span ℚ (Set.range E), S.IsSymm ∧ aux_decl_271 r n * S * (aux_decl_271 r n)ᵀ = 0 := fun S hS => by
    refine Submodule.span_induction (p := fun S _ => S.IsSymm ∧ aux_decl_271 r n * S * (aux_decl_271 r n)ᵀ = 0) ?_ (by simp)
      (fun _ _ _ _ x y => ⟨x.1.add y.1, by rw [Matrix.mul_add, Matrix.add_mul, x.2, y.2, add_zero]⟩)
      (fun a _ _ x => ⟨x.1.smul a, by rw [Matrix.mul_smul, Matrix.smul_mul, x.2, smul_zero]⟩) hS
    rintro _ ⟨j, rfl⟩
    refine ⟨transpose_single _ _ _, ?_⟩
    rw [aux_eq_lem_8103 (aux_eq_lem_15327 n)]; ext a a'; simp [E, single_apply, (aux_ne_lem_95 _ _).symm]
  obtain ⟨p1, p2, aux_sym_838, aux_sym_2364⟩ := aux_eq_lem_4228 l (aux_decl_271 r n) hT
  have aux_sym_2105 := (((l.fld_1691 g r).2.2 T hT).2.2.2.2.2 𝔲 D.symm).1
  refine ⟨fun k' => ⟨?_, ?_⟩, ?_⟩
  · have hX := aux_sym_4537 T hT (w k')
    obtain ⟨c₀, h₀⟩ := ((b.aux_sym_9596 g r M c 𝒯 hg).off T hT).2 none
    have aux_sym_3129 : (fun o : Option (Fin n) => o.elim 1 κ) ≠ 0 := fun e => one_ne_zero (congrFun e none)
    have h_step_45641 : ∀ j, κ j ∈ aux_sym_4696 F.aux_sym_4014 (D'.θ (aux_sym_240 T (w k'))) := fun j => by
      let o : aux_sym_6554 (r + n) := some ⟨(Fin.natAdd r j, Fin.natAdd r j), le_rfl⟩
      have v1 : ∀ i, aux_sym_317 o (Fin.castAdd n i) = aux_sym_317 none i := fun i => by simp [o, aux_sym_317, aux_ne_lem_95]
      have := mem_of_subfield_complex_lem_12 D' F.aux_sym_4014 hX (β := Finsupp.single (o, c₀) 1) (β' := Finsupp.single (none, c₀) 1)
        ⟨by simp, fun S' hS' => by
          obtain ⟨S, -, rfl⟩ := (hu S').1 hS'
          rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), eq_of_matrix_lem_659 (aux_eq_lem_15327 n), eq_of_matrix_lem_659 (aux_eq_lem_15327 n)]
          simp only [v1]; rfl⟩
      simp only [aux_sym_6281, Finsupp.prod_single_index, pow_zero, pow_one] at this
      rw [complex_prod_eq_lem_9 l b.hB1 hT _ v1, complex_prod_eq_lem_9 l b.hB1 hT _ (o₁ := none) (fun _ => rfl), mul_div_mul_left _ _ h₀,
        Finset.prod_eq_single j (fun j' _ h => by simp [o, aux_sym_317, h, ex]) (by simp)] at this
      have e1 : aux_sym_317 o (Fin.natAdd r j) = 1 := by simp [o, aux_sym_317]
      simp only [e1, Rat.cast_one, one_mul, mul_one, hw] at this
      simp only [aux_sym_317, Option.elim, Rat.cast_zero, zero_mul, zero_div, ex, mul_zero, Complex.exp_zero,
        Finset.prod_const_one, div_one] at this
      simpa using sub_mem this (natCast_mem _ k')
    have aux_sym_3184 : ∀ E : Subfield ℂ, (∀ j, κ j ∈ E) → ∀ o o' : Option (Fin n), (o.elim 1 κ / o'.elim 1 κ : ℂ) ∈ E :=
      fun E hE o o' => div_mem (by cases o; exacts [one_mem E, hE _]) (by cases o'; exacts [one_mem E, hE _])
    generalize hK₀ : aux_sym_4696 F.aux_sym_4014 (fun o : Option (Fin n) => o.elim 1 κ) = K₀
    have h_step_15108 : ∀ j, κ j ∈ K₀ := fun j => by
      have := aux_mem_lem_1669 F.aux_sym_4014 (fun o : Option (Fin n) => o.elim 1 κ) none (some j)
      rw [hK₀] at this; simpa using this
    have aux_sym_7842 : K₀ ≤ K := by
      rw [← hK₀]
      exact sup_le (le_of_complex_lem_46 K) (Subfield.closure_le.2 (by rintro _ ⟨o, o', rfl⟩; exact aux_sym_3184 K aux_sym_9236 _ _))
    have r1 := (k.hRK _ _ F.aux_sym_4014 _ _ aux_sym_3129 (D'.aux_sym_82 hX)).2.1
    have r2 := (k.hRK _ _ F.aux_sym_4014 _ _ (D'.aux_sym_82 hX) aux_sym_3129).2.2.1.1 fun o o' => aux_lem_4536 (aux_sym_3184 _ h_step_45641 _ _)
    have aux_sym_1252 : aux_sym_332 K₀ (D.θ T) ≤ aux_sym_332 K₀ (D'.θ (aux_sym_240 T (w k'))) := aux_le_lem_6591 k.hRK (D'.aux_sym_82 hX) (D.aux_sym_82 hT) fun i i' => by
      have := mem_of_subfield_complex_lem_12 D' K₀ hX (aux_lem_9460 (fun x => (ι x.1, x.2)) (fun S' hS' => by
        obtain ⟨S, hS, rfl⟩ := (hu S').1 hS'
        exact ⟨S, hS, fun x => by rw [eq_of_matrix_lem_659 (aux_eq_lem_15327 n)]; simp only [h_step_47526]⟩) (D.hom i' i))
      have e : ∀ x : aux_sym_3063 g r M, co M (aux_sym_240 T (w k')) (ι x.1, x.2) = co M T x := fun x => by
        rw [complex_prod_eq_lem_9 l b.hB1 hT _ (h_step_47526 x.1)]; simp [ι2, ex]
      simp only [aux_eq_lem_11206, e] at this
      exact aux_lem_4536 this
    have aux_sym_8663 : aux_sym_332 K₀ (D'.θ (aux_sym_240 T (w k'))) ≤ aux_sym_332 K₀ (D.θ T) := aux_le_lem_6591 k.hRK (D.aux_sym_82 hT) (D'.aux_sym_82 hX) fun i i' => by
      have := mem_of_subfield_complex_lem_12 D K₀ hT (aux_lem_9460 (fun x => (ρ x.1, x.2)) (fun S hS =>
        ⟨_, (hu _).2 ⟨S, hS, rfl⟩, fun x => by rw [eq_of_matrix_lem_659 (aux_eq_lem_15327 n)]; simp only [hρ]⟩) (D'.hom i' i))
      have e : co M (aux_sym_240 T (w k')) = fun x => co M T (ρ x.1, x.2) * _ := funext fun x => complex_prod_eq_lem_9 l b.hB1 hT _ (hρ x.1) x.2
      have aux_sym_10772 : ∀ β, aux_sym_6281 (fun x : aux_sym_3063 g (r + n) M => ∏ j, ex ((aux_sym_317 x.1 (Fin.natAdd r j) : ℂ) *
          (w k' j * aux_sym_317 x.1 (Fin.natAdd r j)) / 2)) β ∈ aux_sym_4696 K₀ (D.θ T) := fun β =>
        prod_mem fun x _ => pow_mem ((le_sup_left : _ ≤ aux_sym_4696 K₀ _) (tm K₀ h_step_15108 k' x.1)) _
      simp only [aux_eq_lem_11206] at this
      refine aux_lem_4536 ?_
      change aux_sym_6281 _ _ / aux_sym_6281 _ _ ∈ _
      rw [e, aux_lem_22959, aux_lem_22959, mul_div_mul_comm]
      exact mul_mem this (div_mem (aux_sym_10772 _) (aux_sym_10772 _))
    have aux_sym_1726 := ((k.hRK _ _ K₀ _ _ (D.aux_sym_82 hT) (D.aux_sym_82 hT)).2.2.2 K aux_sym_7842).2 fun t ht =>
      aux_lem_18200 (Subfield.closure_le.2 (Set.range_subset_iff.2 h_step_15108)) (aux_sym_4183 t ht)
    have aux_sym_9842 : D'.aux_sym_7125 (aux_sym_240 T (w k')) = aux_sym_332 F.aux_sym_4014 (D'.θ (aux_sym_240 T (w k'))) :=
      (((b.aux_sym_10487 g (r + n) M c 𝒯 hg h_step_2034 D').2.1 F.aux_sym_4014).2.2 _ hX).2.2.1 inferInstance
    rw [of_complex_lem_13 k.hRK aux_sym_5336, hK₀] at r1
    omega
  · obtain ⟨-, aux_sym_1323, -, -, aux_sym_1492⟩ := (l.fld_2226 g r (r + n) (aux_decl_271 r n)).1 T hT
    obtain ⟨aux_sym_4257, -, aux_sym_9620⟩ := aux_sym_1492 _ (aux_sym_2105.aux_sym_9307 l)
    have aux_sym_4065 := aux_sym_9620 ⊥ ((aux_lem_2618 bot_le).trans le_sup_right) (by simp)
    obtain ⟨-, u1, aux_sym_8753, aux_sym_10939⟩ := ((l.fld_1691 g (r + n)).2.2 _ p1).2.2.2.2.2 _ fun S hS => (aux_sym_4639 S hS).1
    obtain ⟨s1, s2⟩ := ((l.fld_256 g (r + n) _ _ u1).2.2.2.1 _ aux_sym_4257).2.2.2.2 fun A hA => aux_lem_6522 l _ (aux_sym_4257.2.1 A hA)
    have aux_sym_10729 : aux_sym_7570 (aux_decl_215 g (Submodule.span ℚ (Set.range E)) ⊔ aux_sym_68 (aux_decl_271 r n) (aux_sym_2974 𝔲 T)) (pull (aux_decl_271 r n) T) :=
      ((l.fld_1691 g (r + n)).2.2 _ p1).1.up (aux_sym_1323.le.trans ((aux_le_lem_9372 _ le_sup_left).trans le_sup_right)) s1.2.1
    have aux_sym_7296 : aux_sym_7570 _ (aux_sym_240 T (w k')) := aux_sym_10729.aux_lem_26489.1 (aux_subset_lem_45 le_sup_left _ (by
      rw [aux_sym_10939]
      refine ⟨_, ?_, rfl⟩
      rw [aux_sym_6275]
      exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨E j, Submodule.subset_span ⟨j, rfl⟩, by ext; simp [aux_sym_267, aux_sym_4062]⟩)))
    have m1 := aux_le_lem_2017 (sup_le (aux_sym_7296.aux_le_lem_7911 l) (le_trans (fun A hA => by
      obtain ⟨S', hS', rfl⟩ := ((l.aux_sym_1008 g (r + n)).2.2.1 h_step_2034 A).1 hA
      obtain ⟨S, hS, rfl⟩ := (hu S').1 hS'
      exact LieSubalgebra.subset_lieSpan ⟨0, 0, 0, S, (le_sup_right : _ ≤ aux_sym_2974 𝔲 T)
        (((l.aux_sym_1008 g r).2.2.1 𝔲 _).2 ⟨S, hS, rfl⟩), by rw [Matrix.zero_mul]⟩) le_sup_right) :
          aux_sym_2974 h_step_2034 (aux_sym_240 T (w k')) ≤ _) (aux_sym_240 T (w k'))
    have aux_sym_1112 := aux_sym_10729.aux_eq_lem_13396 l aux_sym_7296
    rw [aux_sym_8753, aux_sym_9634] at s2
    exact m1.trans (aux_sym_1112.le.trans (by omega))
  · obtain ⟨k', hk⟩ := aux_sym_2624 G l p1 D'.symm E (lin_indep_of_complex_lem_4 aux_sym_5336 hw) fun k => by rw [← aux_sym_6275]; exact isSymm_diagonal _
    rw [← aux_sym_6275] at hk
    have hX := aux_sym_4537 T hT (w k')
    obtain ⟨c1, c2, aux_sym_10146, aux_sym_10046⟩ := aux_eq_lem_15862 l p1 (isSymm_diagonal (Fin.addCases (fun _ => 0) (w k')))
    have back : pull (aux_decl_271 r n)ᵀ (aux_sym_240 T (w k')) = T := by
      have e1 : aux_sym_4062 (aux_decl_271 r n)ᵀ = (aux_sym_4062 (aux_decl_271 r n))ᵀ := rfl
      have e2 : aux_sym_267 (aux_sym_4062 (aux_decl_271 r n))ᵀ = (aux_sym_267 (aux_sym_4062 (aux_decl_271 r n)))ᵀ := rfl
      have aux_sym_7858 : (diagonal (Fin.addCases (fun _ => 0) (w k')) : aux_sym_3628 (r + n)).submatrix (Fin.castAdd n) (Fin.castAdd n) = 0 := by
        ext a a'; simp [diagonal_apply]
      rw [pull, aux_sym_240, c2, aux_sym_10146, aux_sym_10046, p2, aux_sym_838, aux_sym_2364, e1, e2, transpose_transpose, Matrix.mul_assoc (aux_sym_4028 T), aux_eq_lem_10908 (aux_eq_lem_4277 n),
        Matrix.mul_one, Matrix.mul_add, Matrix.add_mul, eq_of_matrix_lem_196 (aux_eq_lem_14689 n), aux_eq_lem_8103 (aux_eq_lem_14689 n), aux_sym_7858, add_zero]
      exact ((l.fld_558 g r).1 T hT).1
    obtain ⟨-, aux_sym_1323, -, -, aux_sym_1492⟩ := (l.fld_2226 g (r + n) r (aux_decl_271 r n)ᵀ).1 _ hX
    have aux_sym_9620 := (aux_sym_1492 _ ((((l.fld_1691 g (r + n)).2.2 _ hX).2.2.2.2.2 h_step_2034 D'.symm).1.aux_sym_9307 l)).2.2 _ hk fun S hS => (aux_sym_4639 S hS).2
    rw [back] at aux_sym_1323 aux_sym_9620
    have m1 := aux_le_lem_2017 (sup_le (aux_sym_1323.le.trans (aux_le_lem_9372 _ le_sup_left)) (fun A hA => by
      obtain ⟨S, hS, rfl⟩ := ((l.aux_sym_1008 g r).2.2.1 𝔲 A).1 hA
      exact LieSubalgebra.subset_lieSpan ⟨0, 0, 0, _, (le_sup_right : _ ≤ aux_sym_2974 h_step_2034 _)
        (((l.aux_sym_1008 g (r + n)).2.2.1 h_step_2034 _).2 ⟨_, (hu _).2 ⟨S, hS, rfl⟩, rfl⟩), by
          rw [Matrix.zero_mul, transpose_transpose, eq_of_matrix_lem_196 (aux_eq_lem_15327 n)]⟩) :
          aux_sym_2974 𝔲 T ≤ aux_sym_68 (aux_decl_271 r n)ᵀ (aux_sym_2974 h_step_2034 (aux_sym_240 T (w k')))) T
    rw [aux_sym_9634] at aux_sym_9620
    exact ⟨k', (Nat.add_le_add_right m1 n).trans aux_sym_9620⟩
end aux_sym_2832
