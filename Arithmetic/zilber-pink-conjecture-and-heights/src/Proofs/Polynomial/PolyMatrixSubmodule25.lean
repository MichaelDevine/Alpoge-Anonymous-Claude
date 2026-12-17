import Proofs.Polynomial.PolyMatrixFinrank5

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace aux_sym_6671.aux_sym_10769.K
open Matrix Polynomial aux_sym_6671.L
open Lie (aux_sym_1028 AuxNs120)
open NormedSpace (exp)
open Lie Top Top.U
variable {D G H : AuxStruct54}

theorem aux_lem_23959 : matrixComplexDef_88 D D 1 := fun x h h' _ c e _ => by
  rw [aux_eq_lem_8533] at c e
  rw [mul_one, one_mul] at e
  exact aux_injective_lem_139 D.mem e ▸ one_mulVec x ▸ c
theorem of_matrix_linear_map_lem_3 (aux_sym_638 : matrixLinearMapComplexDef_9) {α β} (r : matrixComplexDef_88 D G α) (l : aux_sym_10518 G.L H.L β) (i : Function.Injective β.mulVec)
    (f : AuxNs781 H (LinearMap.range β.mulVecLin)) : matrixComplexDef_88 D H (β * α) := fun x h h' a c e z => by
  obtain ⟨γ, u, k⟩ := aux_sym_638 G H β l i f
  have l' : aux_sym_10518 G.L H.L (aux_decl_38 β) := l.aux_decl_221 ℂ
  have v : ∀ y, γ *ᵥ aux_decl_38 β *ᵥ y = y := fun y => by rw [mulVec_mulVec, u, one_mulVec]
  rw [aux_eq_lem_12289] at a c e z
  rw [← mulVec_mulVec] at a c
  refine r x h (γ *ᵥ h') (of_matrix_complex_lem_114 u (l' _).symm a) (v _ ▸ complex_of_matrix_lem_25 k c :) ?_ fun b w => ?_
  · simpa only [← Matrix.mul_assoc, k, Matrix.mul_assoc _ γ, u, mul_one, Matrix.one_mul] using congrArg (γ * ·) e
  rw [← v b, aux_sym_1028, ← aux_sym_10518.aux_sym_1028 k, show _ *ᵥ aux_decl_38 β *ᵥ b = 0 from z _ (by rw [← Matrix.mul_assoc, ← l', Matrix.mul_assoc, w, Matrix.mul_zero]),
    mulVec_zero]
theorem complex_lem_93 {m : ℕ} {F : Fin m → AuxStruct54} {ι π} (d : aux_sym_9779 D F ι π) {x y : aux_sym_3583 D.n ℂ}
    (h : ∀ j, aux_sym_8668 (aux_sym_1028 (F j).L ℂ) (aux_decl_38 (π j) *ᵥ x) (aux_decl_38 (π j) *ᵥ y)) : aux_sym_8668 (aux_sym_1028 D.L ℂ) x y := by
  have o : ∀ i j, j ≠ i → ∀ v, aux_decl_38 (π i) *ᵥ aux_decl_38 (ι j) *ᵥ v = 0 := fun i j e v => by
    rw [mulVec_mulVec, ← aux_eq_lem_12289, d.aux_sym_4253 i j e, aux_decl_38, Matrix.map_zero _ Rat.cast_zero, zero_mulVec]
  have : ∀ s : Finset (Fin m), aux_sym_8668 (aux_sym_1028 D.L ℂ) x (x + ∑ j ∈ s, aux_decl_38 (ι j) *ᵥ aux_decl_38 (π j) *ᵥ (y - x)) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using .refl
    | insert i s n k =>
      have S : aux_sym_10453 D.L (F i).L (aux_decl_38 (ι i)) (aux_decl_38 (π i)) := (d.aux_sym_10448 i).aux_decl_221 ℂ
      obtain ⟨c, e⟩ : ∃ c, x + ∑ j ∈ s, aux_decl_38 (ι j) *ᵥ aux_decl_38 (π j) *ᵥ (y - x) = aux_decl_38 (ι i) *ᵥ aux_decl_38 (π i) *ᵥ x + c := ⟨_, (add_sub_cancel _ _).symm⟩
      have z := congrArg (aux_decl_38 (π i) *ᵥ ·) e
      beta_reduce at z
      rw [mulVec_add, mulVec_add, mulVec_sum, Finset.sum_eq_zero fun j a => o i j (ne_of_mem_of_not_mem a n) _,
        mulVec_mulVec _ (aux_decl_38 (π i)), S.one, one_mulVec, add_right_inj] at z
      rw [Finset.sum_insert n, add_left_comm, e, ← add_assoc, ← mulVec_add, ← mulVec_add, sub_add_cancel]
      exact (e ▸ k :).trans (aux_lem_29561 (aux_decl_38 (ι i) *ᵥ · + c) (aux_decl_38 (ι i) *ᵥ ·) (fun _ _ => by rw [add_sub_add_right_eq_sub, mulVec_sub])
        (fun a b => by
          rw [aux_sym_1028, aux_sym_1028, aux_sym_5935, add_mulVec, mulVec_add, mulVec_add, aux_eq_lem_10312 _ c, aux_sym_6513, S.aux_sym_2211.aux_sym_1028]
          simp only [mulVec_mulVec _ (ad D.L ℂ c), S.aux_sym_5436 c, ← z, aux_eq_zero_lem_1359, Matrix.mul_zero, zero_mulVec, neg_zero, add_zero]) (h i))
  have e : ∑ j, aux_decl_38 (ι j) * aux_decl_38 (π j) = 1 := by
    simp only [← aux_eq_lem_12289]
    exact (map_sum (Rat.castHom ℂ).mapMatrix _ _).symm.trans ((congrArg aux_decl_38 d.sum).trans aux_eq_lem_8533)
  simpa only [aux_lem_14623 e, add_sub_cancel] using this .univ

theorem aux_lem_34 (ext : matrixSubmoduleDef_14) (sp : aux_sym_2902.auxDef_11408) : auxDef_4512 := fun hc aux_sym_6069 aux_sym_10417 aux_sym_7269 up _ aux_sym_638 aux_sym_3790 aux_sym_6786 D aux_sym_1530 => by
  obtain ⟨m, F, π, a, b⟩ := Top.U.aux_decl_456 hc D
  have aux_sym_6833 : ∀ {G α}, aux_sym_10258 D G α 0 → Function.Injective α.mulVec := fun l => (injective_iff_map_eq_zero (mulVecLin _)).2 fun x e => by
    obtain ⟨⟨U, c, u1, aux_sym_8753⟩, -⟩ := sp D
    exact c.inf_eq_bot.le ⟨(aux_sym_8753 _ aux_sym_1530.1.1).2.2 _ aux_sym_1530 trivial, (u1 x).2 (l.ker x e)⟩
  have one : ∀ j, ∃ G α E, aux_sym_10258 (F j) G α 0 ∧ Function.Injective α.mulVec ∧ Nonempty (AuxStruct28 G E) ∧ AuxNs46 G.L ∧ matrixComplexDef_88 (F j) G α := fun j => by
    obtain ⟨J, x, E, r, A, cm, P, y⟩ := aux_sym_6069 _ _ _ (F j).mem (a j).1
    have x' := connectedComponentIn_subset _ _ x
    have aux_sym_9461 : J ≠ 0 := fun z => (a j).2.1 (aux_eq_zero_lem_225 (D := ⟨_, _, J, x'⟩) hc z
      ((connectedComponentIn_eq x).le (mem_connectedComponentIn (F j).mem)))
    obtain ⟨σ, s⟩ := aux_ne_zero_lem_798 P x' aux_sym_9461
    by_cases t : Aᵀ = A ∧ 2 ≤ r
    · obtain ⟨n, L, φ, e1, e2, aux_sym_7858, Q, f, e⟩ := ext _ _ _ x' _ _ _ P E cm cm le_rfl
      exact ⟨⟨n, L, _, e2⟩, _, E, of_matrix_lem_348 hc (of_matrix_lem_74 e1) (matrix_injective_lem_2 e1.1) x (aux_eq_lem_2568 φ ▸ e2) (aux_eq_lem_2568 φ ▸ mem_connectedComponentIn e2),
        matrix_injective_lem_2 e1.1, ⟨auxDef_14120 (D := ⟨n, L, _, e2⟩) Q cm ⟨f, t.1, t.2, σ, e ▸ s⟩⟩, aux_lem_20427 Q e2, 
        Matrix.mul_one (φ.map (Int.cast : ℤ → ℚ)) ▸ of_matrix_linear_map_lem_3
          (H := ⟨n, L, _, e2⟩) aux_sym_638 aux_lem_23959 (of_matrix_lem_74 e1) (matrix_injective_lem_2 e1.1) ⟨linear_map_lem_5 (of_matrix_lem_74 e1), aux_sym_7858.trans (Submodule.span_mono
            fun _ ⟨ω, v, p, q⟩ => ⟨ω, p, _, ⟨v, rfl⟩, q⟩)⟩⟩
    obtain ⟨G, α, l, i, p, q, k, z⟩ := aux_sym_6786 ⟨_, _, J, x'⟩ E r A P cm aux_sym_9461 ((aux_sym_10417 r A _ P.aux_sym_1814.1 (Set.forall_mem_range.2 y)
      ⟨_, ⟨σ, rfl⟩, s⟩).resolve_right fun h => t (h.elim (fun h => (eq_of_matrix_lem_81 h (CartanMatrix.E_isSymm 6)).imp_right fun _ => by omega)
        (·.elim (fun h => (eq_of_matrix_lem_81 h (CartanMatrix.E_isSymm 7)).imp_right fun _ => by omega) fun h =>
          ⟨(eq_of_matrix_lem_81 h.2 (CartanMatrix.D_isSymm r)).1, by omega⟩)))
    refine ⟨G, α, E, ⟨l.lie, l.aux_sym_5619, fun y u => l.mem y ((connectedComponentIn_eq x).le u), fun v e y u => l.ker v e y
      ((connectedComponentIn_eq x).le u)⟩, i, p, q, fun v h h' g c e w => ?_⟩
    have l' : aux_sym_10518 (F j).L G.L (aux_decl_38 α) := aux_sym_10518.aux_decl_221 ℂ l.lie
    obtain ⟨β, u⟩ := aux_sym_7063 i
    replace u := (aux_eq_lem_12289 _ _).symm.trans ((congrArg aux_decl_38 u).trans aux_eq_lem_8533)
    obtain rfl := sub_eq_zero.1 (z (h' - aux_decl_38 α *ᵥ h) (by rw [aux_sym_6328, Matrix.sub_mul, e, l', sub_self]) fun b o => by
      rw [aux_sym_1028, aux_sym_6328, sub_mulVec, show _ *ᵥ b = 0 from w b o, aux_eq_lem_10312, mulVec_mulVec, o, zero_mulVec, neg_zero, sub_zero])
    exact aux_sym_3790 ⟨_, _, J, x'⟩ E r A P t v h (of_matrix_complex_lem_114 u (l' _).symm g) (of_matrix_complex_lem_114 u e (aux_sym_4780 c g).1) fun σ => let ⟨_, d, f⟩ := k σ
      (f v).symm.trans (.trans ⟨mem_of_submodule_complex_lem_2 d (aux_lem_2776 c), mem_of_submodule_complex_lem_2 d c⟩ (f h))
  choose G α E' l i p s r using one
  choose k hk using fun j => up _ _ (p j)
  obtain ⟨G₀, ι, ρ, d⟩ := aux_exists_lem_358 G
  obtain ⟨γ, aux_sym_6713, g⟩ := d.aux_sym_229 (fun j => (a j).2.2.1) b l
  obtain ⟨F₀, ι', ρ', d'⟩ := aux_exists_lem_358 F
  obtain ⟨γ', g1, g'⟩ := d'.aux_sym_229 (fun j => (a j).2.2.1) b fun j => of_matrix_lem_348 (α := 1) hc (fun x => by simp) (fun _ _ => by simp)
    (mem_connectedComponentIn (F j).mem) (by simpa [aux_eq_lem_4667] using (F j).mem) (by
      rw [aux_eq_lem_4667, one_mulVec]; exact mem_connectedComponentIn (F j).mem)
  simp only [mulVec_zero, Finset.sum_const_zero, Matrix.one_mul] at g g' g1
  choose τ t using fun j => show ∃ τ : Matrix (Fin D.n) (Fin (F j).n) ℚ, π j * τ = 1 from
    let ⟨f, e⟩ := (toLin' (π j)).exists_rightInverse_of_surjective
      (Submodule.eq_top_of_finrank_eq ((a j).2.2.2.trans (Module.finrank_fin_fun ℚ).symm))
    ⟨LinearMap.toMatrix' f, toLin'.injective (by rw [toLin'_mul, toLin'_toMatrix', e, toLin'_one])⟩
  obtain ⟨β', u', k'⟩ := aux_sym_638 D F₀ γ' g'.lie (aux_sym_6833 g') ⟨linear_map_lem_5 g'.lie, fun v _ => aux_lem_14623 d'.sum v ▸ sum_mem fun j _ =>
    Submodule.subset_span ⟨ι' j * ρ' j, fun z => by rw [Matrix.mul_assoc, (d'.aux_sym_10448 j).aux_sym_3763, ← Matrix.mul_assoc, ← (d'.aux_sym_10448 j).aux_sym_5436,
      Matrix.mul_assoc], _, ⟨τ j *ᵥ ρ' j *ᵥ v, rfl⟩, by
        rw [mulVecLin_apply, ← mulVec_mulVec, mulVec_mulVec _ (ρ' j), g1, mulVec_mulVec _ (π j), t, one_mulVec]⟩⟩
  have aux_sym_6612 : matrixComplexDef_88 D G₀ γ := fun x h h' q c e z => by
    have v : ∀ y, β' *ᵥ aux_decl_38 γ' *ᵥ y = y := fun y => by rw [mulVec_mulVec, u', one_mulVec]
    refine v x ▸ v h ▸ complex_of_matrix_lem_25 k' (complex_lem_93 d' fun j => ?_)
    have S : aux_sym_10453 G₀.L (G j).L (aux_decl_38 (ι j)) (aux_decl_38 (ρ j)) := (d.aux_sym_10448 j).aux_decl_221 ℂ
    have w : aux_decl_38 (ρ j) * aux_decl_38 γ = aux_decl_38 (α j) * aux_decl_38 (π j) := by rw [← aux_eq_lem_12289, aux_sym_6713, aux_eq_lem_12289]
    have w' : aux_decl_38 (α j) *ᵥ aux_decl_38 (π j) *ᵥ x = aux_decl_38 (ρ j) *ᵥ aux_decl_38 γ *ᵥ x := by rw [mulVec_mulVec, mulVec_mulVec, w]
    rw [mulVec_mulVec, mulVec_mulVec, ← aux_eq_lem_12289, g1]
    refine r j _ _ (aux_decl_38 (ρ j) *ᵥ h') (w' ▸ of_matrix_complex_lem_114 S.one (S.aux_sym_5436 _) q) (w' ▸ complex_of_matrix_lem_25 S.aux_sym_3763 c) ?_ fun b o => ?_
    · have := congrArg (aux_decl_38 (ρ j) * · * aux_decl_38 (τ j)) e
      simp only [← Matrix.mul_assoc, S.aux_sym_3763 h', w] at this
      rwa [Matrix.mul_assoc _ _ (aux_decl_38 γ), w, Matrix.mul_assoc (aux_decl_38 (α j)), (show aux_sym_10518 D.L (F j).L (aux_decl_38 (π j)) from aux_sym_10518.aux_decl_221 ℂ (a j).2.2.1.1) h,
        Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← aux_eq_lem_12289 (π j), t, aux_eq_lem_8533, Matrix.mul_one,
        Matrix.mul_one] at this
    rw [← one_mulVec b, ← S.one, ← mulVec_mulVec, aux_sym_1028, ← S.aux_sym_3763.aux_sym_1028, show _ *ᵥ aux_decl_38 (ι j) *ᵥ b = 0 from z _ (by
      rw [S.inc, Matrix.mul_assoc, w, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (aux_decl_38 (α j)), o]; simp), mulVec_zero]
  classical
  obtain ⟨q, E, r1, r2, cm, sp, e⟩ := aux_sym_7269 (Finset.univ.image E') (G₀.n + ∑ j, k j) fun E h => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
    exact (p j).some.cm
  obtain ⟨D', β, x, y, o, w⟩ := aux_sym_8093 cm (fun j => (d.aux_sym_10448 j).hom (d.aux_sym_3129 j)) (fun j x => ⟨_, (d.aux_sym_10448 j).aux_decl_151 x⟩) (fun x h y _ => by
    rw [eq_of_sum_lem_25 d.sum (x := x) (y := 0) fun j => (h j).trans (mulVec_zero _).symm,
      show aux_sym_8218 (0 : aux_sym_3583 G₀.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]) fun j =>
    have t := e _ (Finset.mem_image_of_mem E' (Finset.mem_univ j))
    hk j E cm t.1 (le_trans (Nat.mul_le_mul_right _ (le_add_left
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)))) t.2)
  have c := aux_lem_29586 g x
  rw [mulVec_zero, add_zero] at c
  refine ⟨D', _, _, ⟨c.lie, fun y u => add_zero (aux_sym_4062 (β * γ) *ᵥ y) ▸ c.mem y u⟩, aux_sym_6833 c, ⟨y, E, o, w, q, r1, r2, fun ν n1 aux_sym_6544 f f1 f2 =>
    sp ν n1 aux_sym_6544 f f1 (f2.trans (le_add_right (β.mulVecLin.finrank_range_le.trans_eq (Module.finrank_fin_fun ℚ))))⟩,
    fun v => ⟨_, mulVec_mulVec v β γ⟩, of_matrix_linear_map_lem_3 aux_sym_638 aux_sym_6612 x.lie ((injective_iff_map_eq_zero β.mulVecLin).2 fun v (h : β *ᵥ v = 0) =>
      eq_of_sum_lem_25 d.sum fun j => (aux_eq_zero_lem_300 (G j).mem (ext_iff_mulVec.2 fun z => ?_)).trans (mulVec_zero _).symm) y⟩
  have aux_sym_8407 : ∀ u z, (β * ι j) *ᵥ ad (G j).L ℚ (ρ j *ᵥ u) *ᵥ z = ad D'.L ℚ (β *ᵥ u) *ᵥ (β * ι j) *ᵥ z := fun u z => by
    rw [mulVec_mulVec, Matrix.mul_assoc, ← (d.aux_sym_10448 j).aux_sym_5436, ← Matrix.mul_assoc, x.lie, Matrix.mul_assoc, mulVec_mulVec]
  rcases (s j).2 (LinearMap.ker (β * ι j).mulVecLin) fun u z h => (((d.aux_sym_10448 j).aux_sym_2211.mul x.lie).aux_sym_1028 u z).trans (by
    rw [show _ *ᵥ z = 0 from h, mulVec_zero]) with n | n
  · exact (n.le ((aux_sym_8407 v z).trans (by rw [h, aux_eq_zero_lem_1359, zero_mulVec]))).trans (zero_mulVec z).symm
  refine ((a j).2.1 (AuxNs5526.matrix_injective_lem_10 (LinearMap.ker_eq_bot.2 (i j)) ((add_zero _).symm.trans ((aux_eq_zero_lem_225 hc (aux_eq_zero_lem_300 (G j).mem
    (ext_iff_mulVec.2 fun z => (aux_sym_10238 (W := ⊥) (fun u _ => ?_) z aux_lem_29828).trans (zero_mulVec z).symm))
      ((l j).mem _ (mem_connectedComponentIn (F j).mem))).trans (mulVec_zero _).symm)))).elim
  rw [← d.aux_sym_3129, ← (d.aux_sym_10448 j).aux_decl_151 u, ← eq_of_matrix_lem_481, ← (aux_lem_22351 (d.aux_sym_10448 j).aux_sym_3763).aux_sym_1028, x.ker _ ((mulVec_mulVec u β (ι j)).trans (n.ge trivial)) _
    (mem_connectedComponentIn G₀.mem), mulVec_zero]
  exact zero_mem _

end aux_sym_6671.aux_sym_10769.K
