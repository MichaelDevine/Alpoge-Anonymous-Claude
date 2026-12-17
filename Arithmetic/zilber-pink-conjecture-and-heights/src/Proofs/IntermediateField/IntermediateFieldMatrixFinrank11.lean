import Proofs.Polynomial.PolyMatrixSubmodule13
import Proofs.Matrix.MatrixSubmoduleLinearMapLe13

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2639.R
open Matrix Module aux_sym_6671.L aux_sym_6671.aux_sym_2902 aux_sym_6671.E aux_sym_6671.LT aux_sym_9078.aux_sym_3096
open Top (AuxNs3660)
open aux_sym_10278 (aux_sym_9701 AuxNs363)
variable {S : aux_sym_10109} {D D' D'' : AuxStruct54} {U : aux_sym_5898 D.n} {y : aux_sym_3583 D.n ℝ}

variable (S U y) in
def AuxNs236 (𝒰 : Set (aux_sym_5898 D'.n)) (α : aux_sym_3340 D D') (B : ℕ) : Prop := (∀ a ∈ U, α *ᵥ a = 0 → a = 0) ∧ ∃ W ∈ 𝒰, ∃ x ∈ aux_sym_4713 W, ∃ k t,
  (S.C D').AuxStruct101 k x ∧ (S.C D').AuxNs211 k x B ∧ finrank ℚ k ≤ B ∧ aux_sym_11009 D' x (U.map α.mulVecLin) t B ∧ aux_sym_4500 D D' U α y x
theorem aux_sym_1319 (X : Ext S) (ty : finrankSubmoduleLinearMapDef_2) (aux_sym_5344 : auxDef_3293 S) (r1 : aux_sym_6736 S) (aux_sym_3555 : auxDef_12687) (aux_sym_2767 : auxDef_1901) (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5655 : F.AuxNs5713)
    (aux_sym_6849 : F.aux_sym_11004) (fd : F.auxDef_4529) (aux_sym_10448 : aux_sym_5618) (p0 : normDef_19) (t1 : AuxNs475) (aux_sym_8421 : aux_sym_3388) {α : aux_sym_3340 D D'} {U₀} (h : D.Hom D' α) (s : AuxNs3660 D' U₀)
    (cr : AuxNs363 D') (l : ∀ a, α *ᵥ a ∈ U₀) : ∃ (𝒰 : Set (aux_sym_5898 D'.n)) (c : ℕ), 𝒰.Finite ∧ (∀ W ∈ 𝒰, AuxNs3660 D' W) ∧
      ∀ y k η U (Z B : ℕ), (S.C D).AuxStruct101 k y → (S.C D).AuxNs211 k y η → AuxNs5436 D U y → finrank ℚ k + η + 2 ≤ Z → Z ^ c ≤ B →
        ∃ γ ∈ D'.aux_sym_5807 3, (∀ a ∈ U, α *ᵥ a = 0 → a = 0) → AuxNs236 S U y 𝒰 (aux_sym_5088 γ * α) B := by
  have a0 : ∀ y ∈ D.X, D'.aux_sym_7570 U₀ (aux_sym_4062 α *ᵥ y) := fun y u => ⟨h.2 y u, s.1.1, aux_lem_33201.2 fun φ => eq_of_matrix_linear_map_lem_13 φ α y ▸ l _⟩
  obtain ⟨N₀, n0⟩ := (aux_sym_10256 _ _ _ (aux_lem_4423 (a0 _ (mem_connectedComponentIn D.mem)))).1
  obtain ⟨c₀, PP, c0, aux_sym_3555⟩ := aux_sym_3555 D'
  have fin : {W | AuxNs3660 D' W ∧ W ∈ ⋃ P ∈ PP, {U | D'.AuxNs313 U N₀ ∧ ∃ y, D'.aux_sym_22 P c₀ y ∧ D'.aux_sym_5787 U y}}.Finite :=
    (PP.finite_toSet.biUnion fun P _ => fd D' P c₀ N₀ c0).subset fun _ => And.right
  obtain ⟨c₁, hm⟩ := X.aux_sym_10991.2.1 D D' α h
  obtain ⟨c₂, r1⟩ := aux_sym_4795 fin fun W u => r1 D' W u.1
  obtain ⟨c₃, aux_sym_2030⟩ := aux_sym_4795 PP.finite_toSet fun P _ => aux_le_lem_4626 aux_sym_2767 aux_sym_10256 aux_sym_5655 aux_sym_10448 p0 t1 D' P c0
  obtain ⟨c₄, aux_sym_5344⟩ := aux_sym_5344 D' cr
  obtain ⟨e₁, aux_sym_8407⟩ : aux_sym_5800 fun Z => (c₁ * Z + Z ^ c₁ + 2) ^ c₂ + N₀ + 2 := by pb
  obtain ⟨c, aux_sym_6691⟩ : aux_sym_5800 fun Z => (c₁ * Z + Z ^ c₁ + (Z ^ e₁) ^ c₃ * Z ^ e₁ + 2) ^ c₄ + (Z ^ e₁) ^ c₃ := by pb
  refine ⟨_, c, fin, fun _ => And.left, fun y k η U Z B aux_sym_7635 h1 ex z b => ?_⟩
  have aux_sym_5940 := h1.1
  have aux_sym_7014 : finrank ℚ k + 2 ≤ Z := Nat.cast_le.1 (show ((_ + 2 : ℕ) : ℝ) ≤ _ by push_cast; linarith)
  replace aux_sym_8407 := aux_sym_8407 Z (by omega)
  replace aux_sym_6691 := (aux_sym_6691 Z (by omega)).trans b
  beta_reduce at aux_sym_8407 aux_sym_6691
  obtain ⟨k₁, -, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := hm y k η aux_sym_7635 h1
  replace aux_sym_5336 := aux_sym_5336.trans (Nat.mul_le_mul_left c₁ (le_self_add.trans aux_sym_7014))
  obtain ⟨γ, g1, P, g2, aux_sym_8244⟩ := aux_sym_3555 _ aux_sym_5555.1
  refine ⟨γ, g1, fun i => ?_⟩
  have aux_sym_1524 := (((lv D' 3).1 γ).1 g1).1
  have h' := aux_lem_4254 h ((lv D' 3).2 γ aux_sym_1524).2.2
  have i' : ∀ a ∈ U, (aux_sym_5088 γ * α) *ᵥ a = 0 → a = 0 := fun a u v => i a u (by rw [← aux_lem_692 γ (α *ᵥ a), mulVec_mulVec a, v, mulVec_zero])
  have w := aux_lem_6514 (U := U) h' aux_sym_7635.1
  have e' := w.aux_sym_3986 ex i' ((Submodule.map_mono ex.2.1).trans (aux_le_lem_10163 h' aux_sym_7635.1))
  rw [show aux_sym_4062 (aux_sym_5088 γ * α) *ᵥ y = aux_sym_47 γ (W.aux_sym_816 α y) by rw [aux_eq_lem_15563, ← mulVec_mulVec, aux_sym_122.aux_eq_lem_9447]; rfl] at w e'
  have o := (aux_sym_122.aux_sym_79 lv aux_sym_6849 aux_sym_1524 (aux_lem_4423 (a0 y aux_sym_7635.1))).1
  have m := aux_sym_122.aux_mem_lem_127 (γ := γ) (a0 y aux_sym_7635.1).2.2
  have u := And.intro (aux_sym_10754 aux_sym_1524 s o.2.1) (Set.mem_biUnion (t := fun P => {U | D'.AuxNs313 U N₀ ∧ ∃ y, D'.aux_sym_22 P c₀ y ∧ D'.aux_sym_5787 U y}) g2
    ⟨aux_sym_122.aux_lem_17073 aux_sym_1524 n0, _, aux_sym_8244, o⟩)
  replace aux_sym_3657 := aux_lem_30694 g1 aux_sym_5555.1 aux_sym_8244.1 (aux_sym_7599 (η' := (Z ^ c₁ : ℕ)) aux_sym_3657 le_rfl ((pow_le_pow_left₀ (by positivity) z c₁).trans_eq
    (Nat.cast_pow _ _).symm))
  replace aux_sym_5555 := (aux_sym_8421 D' _ k₁ _ aux_sym_5555).1 γ g1
  obtain ⟨c', aux_sym_1323, aux_sym_1492⟩ := r1 _ u
  obtain ⟨N, n1, aux_sym_6544⟩ := aux_sym_1492 _ m k₁ _ _ aux_sym_5555 aux_sym_3657 e'
  replace aux_sym_6544 : N ≤ Z ^ e₁ := (show N ≤ (finrank ℚ k₁ + Z ^ c₁ + 2) ^ c' by exact_mod_cast aux_sym_6544).trans
    ((pow_le_pow (by omega) (by omega) aux_sym_1323).trans ((le_self_add.trans le_self_add).trans aux_sym_8407))
  obtain ⟨c'', aux_sym_4257, aux_sym_9620⟩ := aux_sym_2030 P g2
  obtain ⟨t, x, x1, aux_sym_9368, aux_sym_9616, aux_sym_647⟩ := aux_sym_9620 _ (U.map (aux_sym_5088 γ * α).mulVecLin) _ (Z ^ e₁) (by omega) aux_sym_8244 m u.1.1 (aux_lem_22471 fun a _ =>
    ⟨_, l a, mulVec_mulVec a (aux_sym_5088 γ) α⟩) e' ⟨N, aux_sym_6544, n1⟩ ⟨N₀, by omega, aux_sym_122.aux_lem_17073 aux_sym_1524 n0⟩
  have aux_sym_4065 := Nat.pow_le_pow_right (show 0 < Z ^ e₁ by omega) aux_sym_4257
  obtain ⟨k', -, aux_sym_7167, aux_sym_4350, aux_sym_725, -⟩ := aux_sym_5344 _ k₁ _ _ t x _ aux_sym_5555 aux_sym_3657 (aux_lem_8251 e'.1) (aux_lem_296 n1 (pow_pos (show 0 < Z ^ e₁ by omega) c₃))
    (ty _ _ _ e').1 (aux_lem_5183.symm ▸ x1) (aux_lem_5183.symm ▸ aux_sym_9616.aux_sym_6069.1) (aux_sym_647.trans (Int.ofNat_le.2 (aux_sym_4065.trans (Nat.le_mul_of_pos_right _ n1.1))))
  have aux_sym_3922 : ((finrank ℚ k₁ : ℝ) + (Z ^ c₁ : ℕ) + ((Z ^ e₁) ^ c₃ * N : ℕ) + 2) ^ c₄ ≤ B := by
    have := Nat.mul_le_mul_left ((Z ^ e₁) ^ c₃) aux_sym_6544
    exact_mod_cast (Nat.pow_le_pow_left (by omega) c₄).trans (le_self_add.trans aux_sym_6691)
  have h_step_35026 := aux_sym_4065.trans (le_add_self.trans aux_sym_6691)
  exact ⟨i', _, u, x, aux_sym_9368, k', t, aux_sym_4350, aux_sym_7599 aux_sym_725 le_rfl aux_sym_3922, Nat.cast_le.1 (aux_sym_7167.trans aux_sym_3922), ⟨⟨aux_sym_9616.aux_sym_3986.1, aux_sym_9616.aux_sym_3986.2.imp fun _ v =>
    ⟨v.1.trans h_step_35026, v.2⟩⟩, aux_sym_9616.aux_sym_6069.1, fun j => (aux_sym_9616.aux_sym_6069.2.1 j).trans (Int.ofNat_le.2 h_step_35026), aux_sym_9616.aux_sym_6069.2.2⟩,
    Matrix.one_mul (aux_sym_5088 γ * α) ▸ w.comp (aux_lem_14204 x1) fun a v => ⟨a, v, rfl⟩⟩
theorem aux_sym_105 (pa : aux_sym_3450 S) (aux_sym_2616 : aux_sym_10335) (aux_sym_10256 : F.aux_sym_3740) (m0 : aux_sym_67) (k : K) (aux_sym_1771 : aux_sym_9258) (aux_sym_2096 : auxDef_9101) (pc : aux_sym_5976) {𝒰 𝒰'} (cr : AuxNs363 D')
    (f : 𝒰.Finite) (f' : 𝒰'.Finite) (s : ∀ W ∈ 𝒰, AuxNs3660 D' W) (s' : ∀ W ∈ 𝒰', AuxNs3660 D'' W) : ∃ c : ℕ, ∀ U y (α : aux_sym_3340 D D')
      (α' : aux_sym_3340 D D'') B e e' (ψ : aux_sym_9930 D''.n D'.n ℂ), 2 ≤ B → D.aux_sym_5787 U y → AuxNs236 S U y 𝒰 α B → AuxNs236 S U y 𝒰' α' B →
      aux_sym_6941 D'.L (aux_sym_13 (aux_sym_251 D' (U.map α.mulVecLin))) e → aux_sym_6941 D''.L (aux_sym_13 (aux_sym_251 D'' (U.map α'.mulVecLin))) e' → ψ * e = ψ →
      (∀ a ∈ aux_sym_13 U, ψ *ᵥ aux_sym_9701 α *ᵥ a = (e' * aux_sym_9701 α') *ᵥ a) → aux_sym_4528 (B ^ c) ψ := by
  obtain ⟨c, pa⟩ := aux_sym_4795 (f.prod f') fun p u => pa D' p.1 D'' p.2 (s _ u.1) cr (s' _ u.2)
  refine ⟨4 * c, fun U y α α' B e e' ψ b o ⟨i, W, w, x, m, k₁, t, a1, a2, a3, aux_sym_6438, aux_sym_6135⟩
    ⟨i', W', w', x', m', k₂, _, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089⟩ h h' p1 p2 => ?_⟩
  obtain ⟨c', c1, pa⟩ := pa (W, W') ⟨w, w'⟩
  obtain ⟨β, d1, d2⟩ := aux_sym_6135.symm o i
  have d3 : ∀ a ∈ U, (α' * β) *ᵥ α.mulVecLin a = α' *ᵥ a := fun a u => by rw [← mulVec_mulVec, mulVecLin_apply, d1 a u]
  have aux_sym_5663 := d2.comp aux_sym_7089 (aux_lem_22471 fun a u => (d1 a u).symm ▸ u)
  haveI := a1.2.1
  haveI := aux_sym_8407.2.1
  obtain ⟨N, ⟨n1, j, aux_sym_6544⟩, aux_sym_1186⟩ := pa x m x' m' (k₁ ⊔ k₂) B _ _ t B (α' * β) e e' ψ (aux_lem_15314 a1 le_sup_left inferInstance)
    (aux_sym_7599 a2 le_sup_left le_rfl) (aux_lem_15314 aux_sym_8407 le_sup_right inferInstance) (aux_sym_7599 aux_sym_6691 le_sup_right le_rfl) aux_sym_6438 aux_sym_9087.aux_sym_3986.1 aux_sym_9087.aux_sym_3986.2
    ⟨⟨iff_of_complex_lem_116.2 h, iff_of_complex_lem_116.2 h'⟩, ⟨le_antisymm (aux_lem_22471 (aux_lem_22471 fun a u => ⟨a, u, (d3 a u).symm⟩)) (aux_lem_22471 fun a u =>
      ⟨_, ⟨a, u, rfl⟩, d3 a u⟩), fun a u => ⟨aux_lem_22471 (P := fun a => (α' * β) *ᵥ a = 0 → a = 0) (fun a u z => by
        rw [i' a u ((d3 a u).symm.trans z), map_zero]) a u, (aux_sym_5663.2 a u).1⟩⟩, p1, fun a u => (eq_of_complex_lem_866 (B := e' * aux_sym_9701 (α' * β))
          (aux_lem_22471 fun a u => by rw [← mulVec_mulVec, eq_of_matrix_lem_336, d3 a u, mulVecLin_apply, ← eq_of_matrix_lem_336, ← eq_of_matrix_lem_336, p2 _ (aux_lem_15541 u), mulVec_mulVec])
            a u).trans (mulVec_mulVec _ _ _).symm⟩ fun σ u u' _ => aux_lem_24179 aux_sym_2616 aux_sym_10256 m0 k aux_sym_1771 aux_sym_2096 pc ⟨aux_sym_6438.aux_sym_3986.1.1, aux_sym_5663⟩
  have := (IntermediateField.finrank_sup_le k₁ k₂).trans (Nat.mul_le_mul a3 aux_sym_5404)
  refine ⟨N, n1, (show N ≤ (finrank ℚ ↥(k₁ ⊔ k₂) + B + B + 2) ^ c' by exact_mod_cast aux_sym_1186).trans ((pow_le_pow (b := B ^ 4) ?_
    (Nat.one_le_pow _ _ (by omega)) c1).trans_eq (pow_mul _ _ _).symm), fun i l => by simpa using aux_sym_6544 i l⟩
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' b
  ring_nf at this ⊢
  omega
theorem aux_sym_8619 (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_5655 : F.AuxNs5713) (sp : auxDef_11408) {α : aux_sym_3340 D D'} (h : D.Hom D' α) (m : aux_sym_10920 D y U) :
    (∀ a ∈ U, α *ᵥ a = 0 → a = 0) ∨ ∀ a ∈ U, α *ᵥ a = 0 :=
  (Top.AuxNs5526.aux_decl_323 aux_sym_10256 aux_sym_5791 aux_sym_5655 sp m (V := U ⊓ LinearMap.ker α.mulVecLin) inf_le_left fun a u b v => ⟨m.1.1.1.2.1 a u b v.1,
    (((aux_lem_6514 h m.1.1.1.1).2 a u).1 b v.1).trans ((congrArg _ v.2).trans (mulVec_zero _))⟩).imp (fun e _ u v => e.le ⟨u, v⟩)
      fun e _ u => (e.ge u).2
theorem aux_sym_240 (X : Ext S) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_5655 : F.AuxNs5713) (sp : auxDef_11408) (on : aux_sym_2281.auxDef_3747) (D : AuxStruct54) : ∃ (ι : Type) (_ : Fintype ι)
    (E : ι → AuxStruct54) (α : ∀ j, aux_sym_3340 D (E j)) (β : ∀ j, aux_sym_3340 (E j) D), (∀ j, D.Hom (E j) (α j) ∧ AuxNs363 (E j) ∧ ∃ U₀, AuxNs3660 (E j) U₀ ∧
      ∀ a, α j *ᵥ a ∈ U₀) ∧ ∀ U y, AuxNs5436 D U y → aux_sym_10920 D y U → ∀ a ∈ U, ∑ j, β j *ᵥ α j *ᵥ a = a := by
  classical
  obtain ⟨m, F, π, d1, d2⟩ := X.aux_sym_10991.2.2.2 D
  let p := fun j => ∃ g m, Nonempty (aux_sym_2281.aux_sym_280 (F j).L (F j).y₀ g m)
  choose E ι _ e1 e2 aux_sym_7858 using fun j : {j // ¬ p j} => X.aux_sym_10991.1 (F j) ⟨(d1 j).2.1, (d1 j).1.2⟩ j.2
  obtain ⟨⟨V, v1, v2, v3⟩, -⟩ := sp D
  obtain ⟨g, hg⟩ := ((LinearMap.pi fun j => (ι j * π j).mulVecLin).comp (V ⊓ ⨅ j : {j // p j},
    LinearMap.ker (π j).mulVecLin).subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun a u => Subtype.ext
      (v1.disjoint.le_bot ⟨a.2.1, (v2 _).2 (d2 a fun j => (em (p j)).elim (fun c => (Submodule.mem_iInf _).1 a.2.2 ⟨j, c⟩) fun c =>
        (Submodule.finrank_eq_zero.1 (Nat.add_eq_left.1 ((ι ⟨j, c⟩).mulVecLin.finrank_range_add_finrank_ker.trans
          ((finrank_fin_fun ℚ).trans (aux_sym_7858 ⟨j, c⟩).2.1.symm)))).le ((mulVec_mulVec a.1 (ι ⟨j, c⟩) (π j)).trans (congrFun u ⟨j, c⟩)))⟩))
  refine ⟨_, inferInstance, E, fun j => ι j * π j, fun j => LinearMap.toMatrix' (((Submodule.subtype _).comp g).comp
    (LinearMap.single ℚ (fun j => aux_sym_3583 (E j).n ℚ) j)), fun j => ⟨aux_lem_4254 (d1 j).2.2.1 ⟨(aux_sym_7858 j).2.2.1, (aux_sym_7858 j).2.2.2.1⟩, e2 j, _, e1 j,
      fun a => ⟨_, mulVec_mulVec a (ι j) (π j)⟩⟩, fun U y ex aux_sym_6281 a u => ?_⟩
  simp only [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply _ (LinearMap.single ℚ _ _), LinearMap.single_apply, ← map_sum]
  rw [Finset.univ_sum_single fun j => (ι j * π j) *ᵥ a]
  refine congrArg Subtype.val (LinearMap.congr_fun hg ⟨a, (v3 y ex.1.1.1).2.2 U ex.1 u, (Submodule.mem_iInf _).2 fun j =>
    (aux_sym_8619 aux_sym_10256 aux_sym_5791 aux_sym_5655 sp (d1 j).2.2.1 aux_sym_6281).resolve_left (fun i => ?_) a u⟩)
  obtain ⟨_, _, ⟨c⟩⟩ := j.2
  have w := aux_lem_6514 (U := U) (d1 j).2.2.1 ex.1.1.1
  exact (aux_iff_lem_1000.1 ex).2.2 U le_rfl aux_sym_6281.1.2 ex.1 (w.aux_decl_139 (U' := ⊤) i (fun _ _ => trivial) (aux_lem_32513 on c w.1))

end aux_sym_6671.aux_sym_2639.R
