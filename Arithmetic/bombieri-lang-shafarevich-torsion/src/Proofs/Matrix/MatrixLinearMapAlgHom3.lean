import Proofs.MvPolynomial.MvpolyPolyMatrix
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.aux_sym_10572
open Matrix Complex Filter Topology Metric aux_sym_9078.aux_sym_6091
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev aux_sym_180 (j : Bool) : aux_sym_8611 g → aux_sym_8611 (g + g) := Sum.map (aux_sym_240 j) (aux_sym_240 j)
theorem aux_eq_lem_11524 (j : Bool) (a : Fin g) : finSumFinEquiv.symm (aux_sym_240 j a) = cond j (.inr a) (.inl a) := Equiv.symm_apply_apply _ _
theorem aux_eq_lem_4715 (j : Bool) (p : aux_sym_8611 g) : e2 g (aux_sym_180 j p) = cond j (.inr p) (.inl p) := by
  cases j <;> cases p <;> simp [e2, aux_eq_lem_11524]
theorem aux_lem_20930 {i j : Bool} {a b : Fin g} : aux_sym_240 i a = aux_sym_240 j b ↔ i = j ∧ a = b := by
  rw [aux_sym_240, aux_sym_240, Equiv.apply_eq_iff_eq]; cases i <;> cases j <;> simp
theorem aux_eq_lem_4733 (x : aux_sym_8611 (g + g)) : ∃ j p, x = aux_sym_180 j p := by
  rcases h : e2 g x with p | p
  exacts [⟨false, p, (e2 g).injective (h.trans (aux_eq_lem_4715 false p).symm)⟩, ⟨true, p, (e2 g).injective (h.trans (aux_eq_lem_4715 true p).symm)⟩]
section
variable {R : Type} [CommRing R]
theorem aux_eq_lem_4567 (a : Bool → AuxNs196 g R) (i j : Bool) (p q : aux_sym_8611 g) : auxDef_4856 a (aux_sym_180 i p) (aux_sym_180 j q) = if i = j then a j p q else 0 := by
  rw [auxDef_4856, submatrix_apply, aux_eq_lem_4715, aux_eq_lem_4715]; cases i <;> cases j <;> simp
theorem aux_eq_lem_1493 {A B : AuxNs196 (g + g) R} (h : ∀ i j p q, A (aux_sym_180 i p) (aux_sym_180 j q) = B (aux_sym_180 i p) (aux_sym_180 j q)) : A = B := by
  ext x y
  obtain ⟨i, p, rfl⟩ := aux_eq_lem_4733 x
  obtain ⟨j, q, rfl⟩ := aux_eq_lem_4733 y
  exact h i j p q
def matrixAlgHomDef_2 (g : ℕ) (R : Type) [CommRing R] : (Bool → AuxNs196 g R) →ₐ[R] AuxNs196 (g + g) R := .ofLinearMap
  { toFun := auxDef_4856
    map_add' := fun a b => aux_eq_lem_1493 fun i j p q => by simp only [Matrix.add_apply, aux_eq_lem_4567]; split_ifs <;> simp
    map_smul' := fun c a => aux_eq_lem_1493 fun i j p q => by simp only [Matrix.smul_apply, aux_eq_lem_4567]; split_ifs <;> simp }
  (by simp [auxDef_4856]) fun a b => by simp [auxDef_4856, fromBlocks_multiply]
theorem aux_eq_lem_1678 (a : Bool → AuxNs196 g R) : (auxDef_4856 a)ᵀ = auxDef_4856 fun j => (a j)ᵀ := by simp [auxDef_4856, fromBlocks_transpose]
theorem aux_eq_lem_5605 : auxDef_4856 (fun _ => J (Fin g) R) = J (Fin (g + g)) R := aux_eq_lem_1493 fun i j p q => by
  rw [aux_eq_lem_4567]; cases p <;> cases q <;> by_cases h : i = j <;> simp [J, Matrix.one_apply, aux_lem_20930, h]
theorem aux_eq_lem_5206 {R' : Type} [CommRing R'] (f : R → R') (h : f 0 = 0) (a : Bool → AuxNs196 g R) :
    (auxDef_4856 a).map f = auxDef_4856 fun j => (a j).map f := aux_eq_lem_1493 fun i j p q => by
  simp only [Matrix.map_apply, aux_eq_lem_4567]; split_ifs <;> simp [h]
theorem aux_lem_11835 (a b : Bool → AuxNs196 g R) : auxDef_4856 a * auxDef_4856 b = auxDef_4856 fun j => a j * b j := ((matrixAlgHomDef_2 g R).map_mul a b).symm
end
def auxDef_6519 (g : ℕ) : (Bool → aux_sym_5458 g) →* aux_sym_5458 (g + g) where
  toFun γ := ⟨auxDef_4856 fun j => (γ j).1, SymplecticGroup.mem_iff.2 (by
    rw [← aux_eq_lem_5605, aux_eq_lem_1678, aux_lem_11835, aux_lem_11835]; exact congrArg auxDef_4856 (funext fun j => SymplecticGroup.mem_iff.1 (γ j).2))⟩
  map_one' := Subtype.ext (matrixAlgHomDef_2 g ℤ).map_one
  map_mul' γ δ := Subtype.ext (aux_lem_11835 (fun j => (γ j).1) fun j => (δ j).1).symm

theorem aux_lem_4882 : algHomDef_243 := fun g => ⟨fun R _ => ⟨matrixAlgHomDef_2 g R, fun _ => rfl, aux_eq_lem_1678, aux_eq_lem_5605, aux_eq_lem_4567⟩, aux_eq_lem_4733, auxDef_6519 g, fun _ => rfl⟩

def linearMapDef_78 (g : ℕ) : complexDef_360 g →ₗ[ℂ] aux_sym_3628 g where
  toFun := sym
  map_add' v w := by ext i j; simp only [sym, of_apply, Matrix.add_apply]; split_ifs <;> rfl
  map_smul' c w := by ext i j; simp only [sym, of_apply, Matrix.smul_apply]; split_ifs <;> rfl
theorem aux_eq_lem_13595 {τ : aux_sym_3628 g} (h : τ.IsSymm) : sym (aux_sym_1184 τ) = τ := by
  ext i j; simp only [sym, of_apply, aux_sym_1184]; split_ifs; exacts [rfl, h.apply i j]
theorem of_matrix_lem_241 {A B : Matrix (Fin g) (Fin g) ℝ} (hA : A.PosDef) (hB : B.PosDef) : (fromBlocks A 0 0 B).PosDef := by
  refine .of_dotProduct_mulVec_pos (hA.1.fromBlocks (by simp) hB.1) fun x hx => ?_
  have a := hA.posSemidef.dotProduct_mulVec_nonneg (x ∘ .inl)
  have b := hB.posSemidef.dotProduct_mulVec_nonneg (x ∘ .inr)
  rw [star_trivial, fromBlocks_mulVec, dotProduct_block, zero_mulVec, zero_mulVec, add_zero, zero_add]
  by_cases h : x ∘ .inl = 0
  · exact add_pos_of_nonneg_of_pos a (hB.dotProduct_mulVec_pos fun h' => hx (funext (Sum.rec (congrFun h) (congrFun h'))))
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos h) b

theorem aux_lem_25470 : auxDef_13482 := by
  intro l1 aux_sym_4350 aux_sym_725 _ g
  have aux_sym_4960 := fun {g} v => ((aux_sym_4350 g).2.1 v).2
  have sd : ∀ v : Bool → complexDef_360 g, sym (auxDef_4909 v) = _ := fun v => aux_eq_lem_13595 (((aux_sym_4960 _).fromBlocks (by simp) (aux_sym_4960 _)).submatrix _)
  have hs : ∀ v : Bool → complexDef_360 g, (∀ j, v j ∈ aux_sym_7103 g) → auxDef_4909 v ∈ aux_sym_7103 (g + g) := fun v h => ⟨aux_sym_4960 _, by
    have := (of_matrix_lem_241 (h false).2 (h true).2).submatrix finSumFinEquiv.symm.injective
    rw [sd, ← submatrix_map, fromBlocks_map]
    simpa using this⟩
  have aux_sym_1282 : ∀ v : Bool → complexDef_360 g, (∀ j, v j ∈ aux_sym_7103 g) → aux_sym_10930 (auxDef_4909 v) = auxDef_4856 fun j => aux_sym_10930 (v j) := fun v h => by
    refine ((((l1 _).1 _ (hs v h)).2.2.2.2 _).1 ?_).symm
    have c := fun j => (((l1 _).1 _ (h j)).2.2.2.2 (aux_sym_10930 (v j))).2 rfl
    unfold auxDef_6068 at c
    have e : fromRows (sym (auxDef_4909 v)) (1 : aux_sym_3628 (g + g)) = (fromBlocks (fromRows (sym (v false)) (1 : aux_sym_3628 g)) 0 0
        (fromRows (sym (v true)) (1 : aux_sym_3628 g))).submatrix (e2 g) finSumFinEquiv.symm := by
      ext x y
      obtain ⟨i, p, rfl⟩ := aux_eq_lem_4733 x
      rw [submatrix_apply, aux_eq_lem_4715, sd, ← submatrix_one_equiv finSumFinEquiv.symm, ← fromBlocks_one]
      cases i <;> cases p <;> simp only [Sum.map_inl, Sum.map_inr, fromRows_apply_inl, fromRows_apply_inr, submatrix_apply,
        aux_eq_lem_11524] <;> rcases finSumFinEquiv.symm y with _ | _ <;> rfl
    rw [auxDef_6068, e, aux_eq_lem_5206 _ ofReal_zero, auxDef_4856, submatrix_mul_equiv, fromBlocks_multiply, c, c]
    ext x y
    simp only [submatrix_apply, Matrix.smul_apply]
    rcases e2 g x with _ | _ <;> rcases finSumFinEquiv.symm y with _ | _ <;> simp
  refine ⟨fun j => ⟨LinearMap.toContinuousLinearMap
      { toFun := auxDef_10143 j
        map_add' := fun v w => congrArg (fun τ : aux_sym_3628 (g + g) => aux_sym_1184 (τ.submatrix (aux_sym_240 j) (aux_sym_240 j))) ((linearMapDef_78 _).map_add v w)
        map_smul' := fun v w => congrArg (fun τ : aux_sym_3628 (g + g) => aux_sym_1184 (τ.submatrix (aux_sym_240 j) (aux_sym_240 j))) ((linearMapDef_78 _).map_smul v w) },
      fun _ => rfl⟩, ⟨LinearMap.toContinuousLinearMap
      { toFun := auxDef_4909
        map_add' := fun v w => funext fun p => ?_
        map_smul' := fun v w => funext fun p => ?_ }, fun _ => rfl⟩, fun j v h => ⟨aux_sym_4960 _, ?_⟩,
    fun v => ⟨fun j => ?_, fun h => ⟨hs v h, aux_sym_1282 v h, fun γ δ e => ?_, fun κ v' h' e j x => ?_⟩⟩⟩
  · have a : ∀ a b : complexDef_360 g, sym (a + b) = sym a + sym b := (linearMapDef_78 g).map_add
    simp only [auxDef_4909, aux_sym_1184, submatrix_apply, Pi.add_apply, a]
    rcases finSumFinEquiv.symm p.1.1 with _ | _ <;> rcases finSumFinEquiv.symm p.1.2 with _ | _ <;> simp
  · have a : ∀ b : complexDef_360 g, sym (v • b) = v • sym b := (linearMapDef_78 g).map_smul v
    simp only [auxDef_4909, aux_sym_1184, submatrix_apply, Pi.smul_apply, a]
    rcases finSumFinEquiv.symm p.1.1 with _ | _ <;> rcases finSumFinEquiv.symm p.1.2 with _ | _ <;> simp
  · rw [auxDef_10143, aux_eq_lem_13595 ((aux_sym_4960 v).submatrix _)]
    exact h.2.submatrix fun a b e => (aux_lem_20930.1 e).2
  · rw [auxDef_10143, sd, ← ((aux_sym_4350 g).2.1 (v j)).1]
    congr 1; ext a b; cases j <;> simp [aux_eq_lem_11524]
  · obtain rfl : γ = auxDef_6519 g δ := Subtype.ext e
    have a := fun j => ((aux_sym_4350 g).2.2.2 (δ j) _ (h j)).2.1
    have s : ∀ δ, aux_sym_2041 ℝ (auxDef_6519 g δ) = auxDef_4856 fun j => aux_sym_2041 ℝ (δ j) := fun δ => aux_eq_lem_5206 Int.cast Int.cast_zero fun j => (δ j).1
    rw [← ((aux_sym_4350 _).2.1 (auxDef_2809 _ _)).1, (l1 _).2.1 ((aux_sym_4350 _).2.2.2 _ _ (hs v h)).2.1 (hs _ a) ?_, ((aux_sym_4350 _).2.1 _).1]
    refine (((aux_sym_725 _).2.2 _).2 _ (hs v h)).trans (Eq.trans ?_ (aux_sym_1282 _ a).symm)
    rw [auxDef_13176, ← map_inv, s, s, aux_sym_1282 v h, aux_lem_11835, aux_lem_11835]
    exact congrArg auxDef_4856 (funext fun j => (((aux_sym_725 _).2.2 _).2 _ (h j)).symm)
  · have q : ∀ v : Bool → complexDef_360 g, (∀ j, v j ∈ aux_sym_7103 g) → ∀ x y, (Sum.elim x y ∘ e2 g) ⬝ᵥ aux_sym_9137 (sym (auxDef_4909 v)) *ᵥ (Sum.elim x y ∘ e2 g) =
        x ⬝ᵥ aux_sym_9137 (sym (v false)) *ᵥ x + y ⬝ᵥ aux_sym_9137 (sym (v true)) *ᵥ y := fun v h x y => by
      rw [show aux_sym_9137 (sym (auxDef_4909 v)) = auxDef_4856 fun j => aux_sym_9137 (sym (v j)) from (congrArg₂ (fun a b => -(a * b)) aux_eq_lem_5605.symm (aux_sym_1282 v h)).trans
        ((congrArg _ (aux_lem_11835 _ _)).trans (map_neg (matrixAlgHomDef_2 g ℝ) fun j => J (Fin g) ℝ * aux_sym_10930 (v j)).symm), auxDef_4856, submatrix_mulVec_equiv,
        comp_equiv_dotProduct_comp_equiv]
      simp [Function.comp_assoc, fromBlocks_mulVec]
    cases j
    · simpa [q v h, q v' h'] using e (Sum.elim x 0 ∘ e2 g)
    · simpa [q v h, q v' h'] using e (Sum.elim 0 x ∘ e2 g)

theorem aux_lem_19609 : auxDef_14177 := by
  intro aux_sym_4350 _ aux_sym_3338 g d e _ _ h S Γ H U
  obtain ⟨aux_sym_8407, ⟨ι, hι⟩, -, b⟩ := aux_sym_3338 g
  choose π hπ using aux_sym_8407
  have inj : Function.Injective (auxDef_6519 g) := fun γ δ e => funext fun j => Subtype.ext (Matrix.ext fun p q => by
    simpa [auxDef_6519, aux_eq_lem_4567] using congrArg (fun a : aux_sym_5458 (g + g) => a.1 (aux_sym_180 j p) (aux_sym_180 j q)) e)
  let E := (Subgroup.pi Set.univ Γ).equivMapOfInjective (auxDef_6519 g) inj
  have aux_sym_6589 : ∀ {p : aux_sym_953 (g + g) d e} {v : Bool → complexDef_360 g}, (∀ j, (p.1, (v j, p.2.2)) ∈ S j) → ∀ j, v j ∈ aux_sym_7103 g :=
    fun a j => (H j).2 _ (a j)
  refine ⟨_, fun j => (Pi.evalMonoidHom _ j).comp ((Subgroup.subtype _).comp E.symm.toMonoidHom),
    ⟨(H false).1.ne, fun p ⟨v, a, c⟩ => ⟨((H false).1.mem _ (c false)).1, fun γ _ => ((aux_sym_4350 _).2.2.2 γ _ (a ▸ ((b v).2 (aux_sym_6589 c)).1)).1⟩,
      ?_, fun aux_sym_6643 h0 => ?_, fun p ⟨v, a, c⟩ => ?_⟩, fun γ => congrArg (·.1.1) (E.apply_symm_apply γ).symm,
    fun j γ => (E.symm γ).2 j trivial, fun δ a => ⟨E ⟨δ, fun j _ => a j⟩, fun j => congrArg (·.1 j) (E.symm_apply_apply _)⟩⟩
  · rintro _ ⟨δ, a, rfl⟩ p ⟨v, c, c'⟩
    exact ⟨_, (congrArg _ c).trans (((b v).2 (aux_sym_6589 c')).2.2.1 _ δ rfl), fun j => (H j).1.aux_sym_940 _ (a j trivial) _ (c' j)⟩
  · choose r aux_sym_6612 B aux_sym_10729 aux_sym_7296 aux_sym_1455 using fun j => (H j).1.loc aux_sym_6643 h0
    have aux_sym_1771 : ∀ j, ∀ σ ∈ B j, ContinuousAt (fun w => (σ w).2) aux_sym_6643 := fun j σ a =>
      ((aux_sym_7296 j σ a).1 aux_sym_6643 (mem_ball_self (aux_sym_6612 j))).continuousAt.snd
    have aux_sym_3452 : ∀ᶠ w in 𝓝 aux_sym_6643, ∀ j, w ∈ ball aux_sym_6643 (r j) := eventually_all.2 fun j => ball_mem_nhds _ (aux_sym_6612 j)
    have fin := Set.Finite.pi' aux_sym_10729
    have ev : ∀ᶠ w in 𝓝 aux_sym_6643, ∀ σ ∈ {σ : Bool → _ | ∀ j, σ j ∈ B j}, ∀ j,
        ((σ j w).2 = (σ false w).2 ↔ (σ j aux_sym_6643).2 = (σ false aux_sym_6643).2) :=
      (eventually_all_finite fin).2 fun σ a => eventually_all.2 fun j => by
        by_cases c : (σ j aux_sym_6643).2 = (σ false aux_sym_6643).2
        · obtain ⟨W, aux_sym_3055, aux_sym_2416⟩ := U (aux_sym_6643, (σ false aux_sym_6643).2) h0
          filter_upwards [aux_sym_3452, (continuousAt_id.prodMk (aux_sym_1771 _ _ (a false))).preimage_mem_nhds aux_sym_3055,
            (continuousAt_id.prodMk (aux_sym_1771 _ _ (a j))).preimage_mem_nhds (c ▸ aux_sym_3055)] with w x y z
          exact iff_of_true (Prod.ext_iff.1 (aux_sym_2416 ⟨z, j, _, (aux_sym_7296 j _ (a j)).2 w (x j)⟩
            ⟨y, false, _, (aux_sym_7296 _ _ (a false)).2 w (x false)⟩ rfl)).2 c
        · exact (((aux_sym_1771 _ _ (a j)).ne_iff_eventually_ne (aux_sym_1771 _ _ (a false))).1 c).mono fun w x => iff_of_false x c
    obtain ⟨s, s0, hs⟩ := Metric.mem_nhds_iff.1 (aux_sym_3452.and ev)
    refine ⟨s, s0, _, (fin.inter_of_left {σ | ∀ j, (σ j aux_sym_6643).2 = (σ false aux_sym_6643).2}).image
      fun σ w => (ι fun j => (σ j w).1, (σ false w).2), ?_, fun p ⟨v, a, c⟩ x => ?_⟩
    · rintro _ ⟨σ, ⟨a, c⟩, rfl⟩
      have aux_sym_5420 := fun j w x => (aux_sym_7296 j _ (a j)).1 w ((hs x).1 j)
      refine ⟨fun w x => ((ι.analyticAt _).comp (AnalyticAt.pi fun j => analyticAt_fst.comp (aux_sym_5420 j w x))).prod
        (analyticAt_snd.comp (aux_sym_5420 false w x)), fun w x => ⟨_, hι _, fun j => ?_⟩⟩
      have := (aux_sym_7296 j _ (a j)).2 w ((hs x).1 j)
      rwa [← Prod.mk.eta (p := σ j w), ((hs x).2 σ a j).2 (c j)] at this
    · choose δ d1 σ d2 d3 using fun j => aux_sym_1455 j _ (c j) ((hs x).1 j)
      have u := fun j => congrArg Prod.snd (d3 j)
      refine ⟨auxDef_6519 g δ, ⟨δ, fun j _ => d1 j, rfl⟩, _, ⟨σ, ⟨d2, fun j => ((hs x).2 σ d2 j).1 ((u j).symm.trans (u false))⟩, rfl⟩,
        Prod.ext (a.trans ?_) (u false)⟩
      refine Eq.trans (congrArg auxDef_4909 (funext fun j => congrArg Prod.fst (d3 j))) (Eq.trans ?_ (congrArg (auxDef_2809 _) (hι _).symm))
      exact (((b _).2 fun j => (H j).2 _ ((aux_sym_7296 j _ (d2 j)).2 _ ((hs x).1 j))).2.2.1 _ δ rfl).symm
  · choose W aux_sym_3055 aux_sym_2416 using fun j => (H j).1.inj _ (c j)
    have aux_sym_2167 : ∀ {p : aux_sym_953 (g + g) d e} {v}, p.2.1 = auxDef_4909 v → ∀ j, π j p.2.1 = v j := fun {p v} a j => by rw [hπ, a, (b v).1]
    refine ⟨{q | ∀ j, (q.1, (π j q.2.1, q.2.2)) ∈ W j}, eventually_all.2 fun j => ContinuousAt.preimage_mem_nhds
      (f := fun q : aux_sym_953 (g + g) d e => (q.1, (π j q.2.1, q.2.2))) (by fun_prop) (by rw [aux_sym_2167 a]; exact aux_sym_3055 j), ?_⟩
    rintro q ⟨⟨x, x1, aux_sym_9368⟩, aux_sym_9616⟩ q' ⟨⟨y, aux_sym_2778, y2⟩, h_step_28263⟩ e
    have u := fun j => aux_sym_2416 j ⟨aux_sym_9368 j, aux_sym_2167 x1 j ▸ aux_sym_9616 j⟩ ⟨y2 j, aux_sym_2167 aux_sym_2778 j ▸ h_step_28263 j⟩ e
    exact Prod.ext e (Prod.ext (x1.trans ((congrArg auxDef_4909 (funext fun j => congrArg (·.2.1) (u j))).trans aux_sym_2778.symm))
      (congrArg (·.2.2) (u false)))

end aux_sym_9078.aux_sym_10572
