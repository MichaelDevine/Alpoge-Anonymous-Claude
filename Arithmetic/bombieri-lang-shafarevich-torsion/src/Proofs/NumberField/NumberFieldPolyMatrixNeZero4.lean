import Proofs.NumberField.NumberFieldMvpolyMatrixEq10
import Proofs.NumberField.NumberFieldPlacePadicLe

namespace AuxNs4304

open AuxNs2092.K Matrix Module Height

variable {g M H k : ℕ} {Λ Λ' h_step_23841 : AddSubgroup (Fin g → ℂ)} {Ω : Matrix (Fin g) (Fin g) ℂ}

open Polynomial in
theorem finset_sum_lem_13 (R : List (List ℤ)) : ∃ Z : Finset ℂ, Z.card ≤ (R.map List.length).sum ∧
    ∀ x : ℂ, ∀ l ∈ R, (∃ a ∈ l, a ≠ 0) → l.foldr (fun (a : ℤ) s => a + x * s) 0 = 0 → x ∈ Z := by
  classical
  have one (l : List ℤ) : ∃ P : ℂ[X], P.natDegree ≤ l.length ∧ (P = 0 → ∀ a ∈ l, a = 0) ∧
      ∀ x, P.eval x = l.foldr (fun (a : ℤ) s => a + x * s) 0 := by
    induction l with
    | nil => exact ⟨0, le_rfl, by simp, by simp⟩
    | cons a l ih =>
      obtain ⟨P, d, z, e⟩ := ih
      refine ⟨C (a : ℂ) + X * P, ?_, fun o => ?_, fun x => by simp [e]⟩
      · rw [natDegree_C_add, List.length_cons, add_comm]
        exact natDegree_mul_le.trans (add_le_add natDegree_X_le d)
      · obtain rfl : a = 0 := by simpa using congrArg (eval 0) o
        exact List.forall_mem_cons.2 ⟨rfl, z (by simpa using o)⟩
  induction R with
  | nil => exact ⟨∅, le_rfl, by simp⟩
  | cons l R ih =>
    obtain ⟨Z, c, m⟩ := ih
    obtain ⟨P, d, z, e⟩ := one l
    refine ⟨P.roots.toFinset ∪ Z, (Finset.card_union_le _ _).trans (add_le_add
      ((Multiset.toFinset_card_le _).trans ((card_roots' P).trans d)) c), fun x => List.forall_mem_cons.2
        ⟨fun ⟨a, h, o⟩ r => ?_, fun l h o r => Finset.mem_union_right _ (m x l h o r)⟩⟩
    exact Finset.mem_union_left _ (Multiset.mem_toFinset.2 ((mem_roots fun q => o (z q a h)).2 ((e x).trans r)))

theorem number_field_matrix_le_lem_8 (M₀ : M ≠ 0) (h_step_21241 : 8 ∣ M) (level : auxDef_8533 g ∣ M) (H : ℕ) :
    ∃ S : Finset (Matrix (Fin g) (Fin g) ℂ), S.card ≤ ((listDef_27 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map
      List.length).sum ^ (M ^ g * M ^ g * (M ^ g * M ^ g)) ∧ ∀ (L : Type) [Field L] [NumberField L]
      (z : AuxNs4635 g M L), finrank ℚ L ≤ H → mulHeight z.y ≤ H → ∃ Ω ∈ S, linearMapComplexDef_27 (auxDef_170 z.Ω) (auxDef_170 Ω) := by
  classical
  obtain ⟨Z, c, m⟩ := finset_sum_lem_13 (listDef_27 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1))
  let code (Ω : {Ω : Matrix (Fin g) (Fin g) ℂ // aux_sym_4990 Ω}) (b : aux_sym_6119 (Fin g) M × aux_sym_6119 (Fin g) M) :=
    aux_sym_1156 M Ω.1 b.1 / aux_sym_1156 M Ω.1 b.2
  refine ⟨(Fintype.piFinset fun _ => Z).image fun x => if h : ∃ Ω, code Ω = x then h.choose.1 else 0,
    Finset.card_image_le.trans ?_, fun L _ _ z hd hy => ?_⟩
  · simpa using Nat.pow_le_pow_left c _
  have h : ∃ Ω, code Ω = code ⟨_, z.aux_sym_5808⟩ := ⟨_, rfl⟩
  refine ⟨h.choose.1, Finset.mem_image.2 ⟨_, Fintype.mem_piFinset.2 fun b => ?_, dif_pos h⟩, ?_⟩
  · obtain ⟨κ, aux_sym_6518, e⟩ := z.aux_sym_8965
    obtain ⟨l, a, o, r⟩ := ne_zero_of_finrank_ring_hom_lem z.i hd ((aux_le_lem_8101 z.y b.1 b.2).trans hy)
    refine m _ l a o ?_
    simpa only [code, e, map_div₀, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ aux_sym_6518, Function.comp_apply] using r
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (aux_ne_zero_lem_1156 z.aux_sym_5808 (even_iff_two_dvd.2 (.trans (by decide) h_step_21241)) M₀ 0)
  replace hb : aux_sym_1156 M z.Ω b ≠ 0 := fun q => hb (by
    rw [aux_eq_lem_13289 z.aux_sym_5808, aux_sym_79, zero_add, show aux_sym_4578 _ _ = 0 from q, mul_zero, Pi.zero_apply])
  refine aux_lem_21714 z M₀ level h.choose.2 (κ := aux_sym_1156 M z.Ω b / aux_sym_1156 M h.choose.1 b) (funext fun a => ?_)
  rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, show _ / _ = _ / _ from congrFun h.choose_spec (a, b),
    div_mul_cancel₀ _ hb]

theorem complex_finset_le_of_matrix_lem (k₀ : k ≠ 0) (Ω : Matrix (Fin g) (Fin g) ℂ) : ∃ S : Finset (AddSubgroup (Fin g → ℂ)),
    S.card ≤ 2 ^ k ^ (g + g) ∧ ∀ Λ ≤ auxDef_170 Ω, (∀ z ∈ auxDef_170 Ω, k • z ∈ Λ) → Λ ∈ S := by
  classical
  have := NeZero.mk k₀
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin g ⊕ Fin g → ℤ) →+ Fin g → ℂ, auxDef_170 Ω = φ.range := ⟨_, rfl⟩
  rw [hφ]
  let r (m : Fin g ⊕ Fin g → ℤ) (j) : ZMod k := m j
  refine ⟨Finset.univ.image fun T : Set _ => .closure (φ '' (r ⁻¹' T)), Finset.card_image_le.trans (by simp),
    fun Λ le h => Finset.mem_image.2 ⟨r '' (φ ⁻¹' Λ), Finset.mem_univ _, le_antisymm ?_ fun v aux_sym_6589 => ?_⟩⟩
  · rw [AddSubgroup.closure_le]
    rintro _ ⟨m, ⟨m', a, e⟩, rfl⟩
    choose q hq using fun j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun e j)
    rw [show m = m' + k • q from funext fun j => by simp [← hq], map_add, map_nsmul]
    exact add_mem a (h _ ⟨q, rfl⟩)
  · obtain ⟨m, rfl⟩ := le aux_sym_6589
    exact AddSubgroup.subset_closure ⟨m, ⟨m, aux_sym_6589, rfl⟩, rfl⟩

theorem of_computable_lem_62 {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (p : computableDef_99) (hM : Computable M) (hC : Computable₂ C)
    (h : auxDef_7746 M C) (level : ∀ g, auxDef_8533 g ∣ M g) : auxDef_3656 := by
  classical
  obtain ⟨H, hH, k⟩ := number_field_matrix_ne_zero_lem_2 p hM hC h
  obtain ⟨W, hW, e⟩ : ∃ W : ℕ → ℕ, Computable W ∧ ∀ H, W H =
      ((listDef_27 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum :=
    ⟨_, AuxNs1944.aux_sym_7783.computable_sum_of_list_lem_4 (AuxNs1944.aux_sym_7783.map computable_lem_819 (AuxNs1944.aux_sym_7783.aux_decl_250 .snd)), fun _ => rfl⟩
  have hB : Computable fun x : ℕ × ℕ => W (3 ^ H x.1) ^ (M x.2 ^ x.2 * M x.2 ^ x.2 * (M x.2 ^ x.2 * M x.2 ^ x.2)) *
      2 ^ x.1.factorial ^ (x.2 + x.2) := by fun_prop
  refine ⟨_, AuxNs1944.aux_sym_7783.computable_sum_of_list_lem_4 (AuxNs1944.aux_sym_7783.map (h := fun n g => W (3 ^ H n) ^ (M g ^ g * M g ^ g * (M g ^ g * M g ^ g)) *
    2 ^ n.factorial ^ (g + g)) (AuxNs1944.aux_sym_7783.aux_lem_230 .succ) hB), fun n g hg => ?_⟩
  obtain ⟨S, c, m⟩ := number_field_matrix_le_lem_8 (h g).1 (h g).2.1 (level g) (3 ^ H n)
  choose T c' m' using complex_finset_le_of_matrix_lem (g := g) n.factorial_ne_zero
  refine ⟨S.biUnion T, (Finset.card_biUnion_le_card_mul _ _ _ fun Ω _ => c' Ω).trans
    ((Nat.mul_le_mul_right _ (e _ ▸ c)).trans (list_sum_le_lem_4 (fun g => W (3 ^ H n) ^ (M g ^ g * M g ^ g *
      (M g ^ g * M g ^ g)) * 2 ^ n.factorial ^ (g + g)) hg)), ?_⟩
  rintro _ ⟨K, _, A, σ, U, t, u, Ω, N, rfl, hK, good, x, s, d, a, b, rfl⟩
  obtain ⟨L, _, z, rfl, deg, ht⟩ := k n K A σ U t u Ω N hK hg good x s d
    (fun v q => (a v q).imp fun _ => Eq.symm) fun v => b _ ⟨v, rfl⟩
  obtain ⟨Ω, mem, φ, hφ⟩ := m L z (deg.trans (Nat.lt_pow_self (by decide)).le) (aux_le_lem_8027 ht)
  let ψ := φ.symm.trans (N.toLinearEquiv' (N.invertibleOfIsUnitDet d.isUnit))
  refine ⟨u.ker.comap ψ.toLinearMap.toAddMonoidHom, Finset.mem_biUnion.2 ⟨Ω, mem, m' _ _ (fun v q => ?_)
    fun v q => ?_⟩, ψ.symm, fun v => iff_of_eq (congrArg (· ∈ u.ker) (ψ.apply_symm_apply v))⟩
  · exact φ.apply_symm_apply v ▸ (hφ _).2 (a _ q)
  · rw [AddSubgroup.mem_comap, map_nsmul, AddMonoidHom.mem_ker, map_nsmul]
    exact b _ ((hφ _).1 ((φ.apply_symm_apply v).symm ▸ q))

end AuxNs4304
