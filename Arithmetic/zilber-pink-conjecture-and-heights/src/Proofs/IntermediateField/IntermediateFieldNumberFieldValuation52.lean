import Proofs.Matrix.MatrixComplexNormLe5
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly150
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationEqZero
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation16

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.H.U
open Matrix Complex aux_sym_9078.aux_sym_3096 aux_sym_9078.aux_sym_6091.aux_sym_5345
open MvPolynomial (aeval eval monomial)
open aux_sym_9078.F (aux_sym_138)
open aux_sym_9078.aux_sym_6091 (auxDef_9977 AuxNs3849 aux_sym_68)
open scoped IntermediateField
def complexDef_170 {D : AuxStruct54} (C : D.AuxNs171) (ζ : ℂ) (m n : ℕ) := aux_sym_4729.AuxNs4961.aux_sym_2926 fun h : finrankComplexDef_7 ∧ aux_sym_2361 C ζ ∧ AuxNs6837 C => h.1 D C ζ h.2.1 m n h.2.2
theorem le_of_complex_lem_92 (aux_sym_6922 : auxDef_5028) (aut : aux_sym_9078.F.auxDef_11238) (D : AuxStruct54) (C : D.AuxNs171) (ζ : ℂ) (z : aux_sym_2361 C ζ) (m n : ℕ) : ∃ c ≤ 3, complexDef_170 C ζ m n c := ⟨3, le_rfl, by
  intro L _ _ _ I T ξ S X Z ev N m₀ l Y Λ G aux_sym_1403 aux_sym_5471 ok
  classical
  refine ⟨fun j a => ?_, ?_⟩
  · obtain ⟨p, ⟨p1, p2, aux_sym_838⟩, e⟩ := aux_sym_196 ok
    obtain ⟨q, aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620⟩ := poly_coeff_eq_zero_of_mvpoly_lem p1 (e j a) ((N : L) ^ Y)
    have nN : (N : ℝ) ≤ 2 ^ X := by exact_mod_cast aux_sym_1403.le
    have aux_sym_1186 := aux_lem_22738 (Y := Y) aux_sym_5471
    refine ((AuxNs366.aux_lem_294 _ L T aux_sym_1403.basis _ (X * Y) (2 ^ (X * Y + (Y + X * Y)) * 2 ^ (X * Y * Y)) (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ one_le_two) (one_le_pow₀ one_le_two))).2.1 q aux_sym_1323 aux_sym_4257 fun k h => ?_).mono (by omega) ?_
    · rw [aux_sym_9620 k h]
      refine ((aux_sym_9274 aux_sym_1403 (I.u j) (aux_sym_838 k)).mul (((aux_sym_4240.natCast N).pow Y).pow _)).mono ?_ (mul_le_mul_of_nonneg_left ?_ (by positivity))
      · simpa using Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt h)
      · rw [pow_mul, pow_mul]
        exact (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ N.cast_nonneg nN Y) _).trans
          (pow_le_pow_right₀ (one_le_pow₀ (one_le_pow₀ one_le_two)) (by omega))
    · have : (q.natDegree : ℝ) ≤ 2 ^ Y := by exact_mod_cast (aux_sym_1492.trans_le p2).trans Nat.lt_two_pow_self.le
      refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
      rw [← pow_add, ← pow_add]
      exact pow_le_pow_right₀ one_le_two aux_sym_1186
  have al : Algebra.IsAlgebraic (AuxNs187 T) L := aux_sym_1403.basis.isAlgebraic_field
  have aux_sym_9065 := aux_sym_4293 aux_sym_1403.basis
  have aux_sym_2616 := ((Set.finite_range (G.U false)).union (Set.finite_range (G.U true))).to_subtype
  let E := IntermediateField.adjoin (AuxNs187 T) (Set.range ξ)
  let K := IntermediateField.adjoin E (Set.range (G.U false) ∪ Set.range (G.U true))
  have e : G.K T ξ = K.restrictScalars (AuxNs187 T) := by
    rw [IntermediateField.adjoin_adjoin_left, aux_sym_9917.K, ← Set.union_assoc]
  have aux_sym_6275 : FiniteDimensional (AuxNs187 T) E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral
  have aux_sym_7216 : FiniteDimensional E K :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral.tower_top
  have := Fintype.ofFinite Λ.G
  have rk := aux_sym_9078.AuxNs2418.aux_lem_550 (D := Bool → Λ.G) K (fun ι d => ∀ j a h, ι ⟨G.U j a, h⟩ = Λ.aux_sym_8248 (d j) (G.U j) a)
    (fun ι => by
      obtain ⟨s, hs⟩ := aux_sym_9078.AuxNs2418.ring_hom_complex_eq_lem_23 aut (G.j.comp K.val.toRingHom) (G.j.comp ι.toRingHom)
      replace hs : ∀ x h, G.j (ι ⟨x, h⟩) = s (G.j x) := fun x h => (hs ⟨x, h⟩).symm
      choose d hd using eq_of_ring_hom_complex_lem_20 aux_sym_6922 z ok (s := s) fun i => by
        have m : ξ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
        exact (hs _ (K.algebraMap_mem ⟨_, m⟩)).symm.trans (congrArg G.j (ι.commutes ⟨_, m⟩))
      exact ⟨d, fun j a h => G.j.injective ((hs _ h).trans (hd j a))⟩)
    fun ι ι' d h h' => IntermediateField.algHom_ext_of_eq_adjoin E rfl (by
      rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩) <;> exact (h _ _ _).trans (h' _ _ _).symm)
  rw [e]
  refine ⟨FiniteDimensional.trans (AuxNs187 T) E K, (Module.finrank_mul_finrank (AuxNs187 T) E K).ge.trans ?_⟩
  rw [Fintype.card_fun, Fintype.card_bool, ← Nat.card_eq_fintype_card] at rk
  exact Nat.mul_le_mul aux_sym_1403.rank (rk.trans (Nat.pow_le_pow_left Λ.card.2 2))⟩
end aux_sym_6671.H.U
namespace aux_sym_6671.H.U
open Matrix Complex aux_sym_9078.aux_sym_3096 aux_sym_9078.aux_sym_6091.aux_sym_5345
open MvPolynomial (aeval eval monomial)
open aux_sym_9078.F (aux_sym_138)
open aux_sym_9078.aux_sym_6091 (auxDef_9977 AuxNs3849 aux_sym_68)
open scoped IntermediateField
attribute [local irreducible] aux_sym_4729.A
variable {D : AuxStruct54} (C : D.AuxNs171) {ζ : ℂ}
theorem aux_lem_32968 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (r : aux_sym_9078.aux_sym_6091.auxDef_10561) (m : ℕ) (aux_sym_8407 : m ≤ aux_sym_6930) (aux_sym_6691 : C.r 3 ≤ aux_sym_6930) : ∃ c ≤ aux_sym_4729.A 3 aux_sym_6930,
    ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (S : Fin m → ℂ) (X Z : ℕ) (T : σ → L) ξ ev N (I : AuxStruct7 C m), AuxNs400 S X Z T ξ ev N → 2 ≤ X → X ^ c ≤ Z →
    (∀ f : MvPolynomial (Fin m) ℤ, aux_sym_4958 f X (2 ^ X) → aeval S f = 0 → aeval ξ f = 0) ∧ (Is I X S → Is I X ξ) := by
  obtain ⟨c, q, H⟩ := aux_sym_4729.H.aux_decl_580 (r m aux_sym_6930 aux_sym_8675 aux_sym_8407)
  refine ⟨(C.r 3 + 1) * c, by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675,
    fun σ _ L _ _ _ S X Z T ξ ev N I h aux_sym_9368 aux_sym_5944 => ?_⟩
  obtain ⟨Y, aux_sym_2778, y2, h_step_28263⟩ : ∃ Y, C.r 3 + 1 ≤ Y ∧ X ≤ Y ∧ Y ^ c ≤ Z :=
    ⟨X ^ (C.r 3 + 1), (Nat.lt_pow_self aux_sym_9368).le, Nat.le_self_pow (by omega) X, pow_mul X _ c ▸ aux_sym_5944⟩
  replace H := H σ L S X Y Z T ξ ev N h (by omega) y2 h_step_28263
  have K : ∀ {f f' : MvPolynomial (Fin m) ℤ} {D D' B B'}, aux_sym_4958 f D B → aux_sym_4958 f' D' B' → D ≤ Y → D' ≤ Y →
      B + B' ≤ 2 ^ 2 → aeval S f = aeval S f' → aeval ξ f = aeval ξ f' := fun p p' d d' b e => by
    rw [← sub_eq_zero, ← map_sub] at e ⊢
    exact H _ (((p.mono d le_rfl).aux_sym_60 (p'.mono d' le_rfl)).mono le_rfl (b.trans (pow_le_pow_right₀ one_le_two (by omega)))) e
  have x := aux_sym_4958.X (σ := Fin m)
  have cd : ∀ Q : Finset (Fin (C.r 3)), Q.card + 1 ≤ Y := fun Q => by have := Q.card_le_univ.trans_eq (Fintype.card_fin _); omega
  refine ⟨fun f p => H f (p.mono y2 (pow_le_pow_right₀ one_le_two y2)), fun ⟨⟨Q, q, A, a, a', e⟩, e1, e2⟩ =>
    ⟨⟨Q, q, A, a, a', fun j => ?_⟩, fun t => ⟨(e1 t).1.imp fun c e => ?_, fun c => ?_⟩, fun t Q q => ?_⟩⟩
  · have := cd Q
    simpa using K ((x (I.χ j)).mul (aux_sym_9078.aux_sym_6091.I.prod_mem_lem_28 Q (I.u j))) ((x I.z).pow A) (by omega) (by omega) (by norm_num)
      (by simpa using e j)
  · simpa using K (x I.z) ((x (I.u false c)).aux_sym_60 (x (I.u true c))) (by omega) (by omega) (by norm_num) (by simpa using e)
  · simpa using K ((x (I.u false c)).aux_sym_60 (x (I.u true c))) ((x I.z).mul (x (I.ρ c))) (by omega) (by omega) (by norm_num)
      (by simpa using (e1 t).2 c)
  · have := cd Q
    simpa using K (aux_sym_9078.aux_sym_6091.I.prod_mem_lem_28 Q (I.u false)) ((x I.z).mul (x (I.μ Q))) (by omega) (by omega) (by norm_num)
      (by simpa using e2 t Q q)
theorem aux_lem_716 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (h_step_34477 : intermediateFieldMvpolyFinrankDef_3) (hST : auxDef_13006) (h_step_11193 : aux_sym_9078.aux_sym_6091.auxDef_9282) (h_step_3885 : aux_sym_9078.aux_sym_6091.auxDef_663) (h_step_12279 : aux_sym_9078.aux_sym_6091.numberFieldFinrankRingHomDef_47) (aux_sym_4629 : intermediateFieldRingHomAlgHomDef_4) (aux_sym_6922 : auxDef_5028)
    (aut : aux_sym_9078.F.auxDef_11238) (z : aux_sym_2361 C ζ) (m₀ m c₁ n : ℕ) (aux_sym_3389 : m₀ ≤ aux_sym_6930) (aux_sym_8407 : m ≤ aux_sym_6930) (aux_sym_6691 : c₁ ≤ aux_sym_6930) (aux_sym_5404 : n ≤ aux_sym_6930)
    (h_step_47016 : ∃ c ≤ aux_sym_4729.A 260 aux_sym_6930, aux_sym_4729.H.auxDef_3564 C ζ m n c) (aux_sym_10448 : ∃ c ≤ aux_sym_6930, aux_sym_4729.H.auxDef_11365 C ζ m₀ c) : ∃ c ≤ aux_sym_4729.A 261 aux_sym_6930,
    ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (I : AuxStruct7 C m) x (k : AuxStruct297) [NumberField k] (y : Fin m → k) (P X Z : ℕ) (T : Fin (n + 1) → L) (ξ : Fin m → L) (ev : aux_sym_4464 T →+* ℂ)
    (N : ℕ) U (N₀ : ℕ) v (𝒬 : Finset ℕ) w, AuxStruct249 I ζ x (fun i => y i) X Z T ξ ev N → X ^ c ≤ Z → y I.z ≠ 0 →
    auxDef_4041 D U (x false) → D.AuxNs244 U N₀ v → Module.finrank ℚ k ≤ X → N₀ ≤ 2 ^ X → P ≤ X →
    (∀ f : MvPolynomial (Fin m) ℤ, aux_sym_4958 f X (2 ^ X) → aeval (fun i => (y i : ℂ)) f = 0 → aeval ξ f = 0) →
    algHomPrimeComplexDef I ζ m₀ c₁ P x y v 𝒬 w → aux_sym_270 D (x false) (X ^ c) ∨
      ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / X + X ^ c := by
  classical
  obtain ⟨c2, aux_sym_1492, h_step_47016⟩ := h_step_47016
  obtain ⟨aux_sym_10146, aux_sym_4257, hH⟩ := le_of_complex_lem_92 aux_sym_6922 aut D C ζ z m n
  obtain ⟨aux_sym_4544, aux_sym_4065, h_step_34477⟩ := aux_sym_4729.H.aux_decl_580 (h_step_34477 n aux_sym_6930 aux_sym_8675 aux_sym_5404)
  obtain ⟨aux_sym_6327, aux_sym_3922, aux_sym_10448⟩ := aux_sym_10448
  obtain ⟨aux_sym_6317, h_step_35026, h7⟩ := aux_sym_3620.aux_sym_1315.ex <| (((aux_sym_3620.aux_sym_1315.aux_decl_6.add (aux_sym_3620.aux_sym_1315.aux_decl_6.pow aux_sym_6327)).pow c₁).add (aux_sym_3620.aux_sym_1315.aux_decl_6.pow aux_sym_6327)).add
    ((aux_sym_3620.aux_sym_1315.const m).add ((aux_sym_3620.aux_sym_1315.const 2).mul ((aux_sym_3620.aux_sym_1315.const m₀).mul (aux_sym_3620.aux_sym_1315.aux_decl_6.pow aux_sym_6327))))
  obtain ⟨c, q, hc⟩ := aux_sym_4729.AuxNs4961.aux_decl_311 (i := 261) (aux_sym_4729.H.aux_decl_580 (aux_le_lem_6471 n c2 (aux_sym_10146 + 1) 3 aux_sym_4544 aux_sym_6317 (aux_sym_4729.A 260 aux_sym_6930) (aux_sym_4729.AuxNs4961.aux_sym_7269 aux_sym_8675) (aux_sym_4729.AuxNs4961.aux_sym_151 aux_sym_5404) aux_sym_1492 (aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by omega))
    (aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide)) (aux_sym_4729.AuxNs4961.up aux_sym_4065) (by
      subst h_step_35026
      exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply max_le)))
  refine ⟨c, q, fun L _ _ _ I x k _ y P X Z T ξ ev N U N₀ v 𝒬 w hd aux_sym_5944 hz aux_sym_5150 hpr hk hN₀ aux_sym_4627 rel hQ => ?_⟩
  clear q aux_sym_1492 aux_sym_4257 aux_sym_4065 aux_sym_3922 h_step_35026 aux_sym_3389 aux_sym_8407 aux_sym_6691 aux_sym_5404
  have aux_sym_5471 := hd.two
  have aux_sym_514 : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X aux_sym_5471 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases h_step_47016 L I x _ X Z T ξ ev N U N₀ v (aux_sym_4889 n c2 X) hd (aux_sym_514.trans aux_sym_5944) aux_sym_5150 hpr hN₀ with h | ⟨J, aux_sym_2733, aux_sym_5952, h_step_27322, h_step_12163, h_step_16038, hl⟩
  · exact .inl (aux_lem_9130 h (by exact_mod_cast aux_sym_514))
  right
  have aux_sym_5868 : X ≤ aux_sym_4598 n c2 X := Nat.le_add_left _ _
  obtain ⟨l, lp, aux_sym_6285, aux_sym_4378, aux_sym_9989, ⟨Λ⟩⟩ := aux_sym_10448 (aux_sym_4598 n c2 X) aux_sym_2733 (aux_sym_5471.trans aux_sym_5868) h_step_12163
    (h_step_16038.trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  replace h7 := h7 _ (aux_sym_5471.trans aux_sym_5868)
  replace hc := fun N => hc X aux_sym_5471 _ N le_rfl
  beta_reduce at h7
  generalize aux_sym_4598 n c2 X ^ aux_sym_6327 = Y at aux_sym_4378 Λ h7
  generalize aux_sym_4598 n c2 X ^ aux_sym_6317 = b at h7 hc
  obtain ⟨G, aux_sym_6025, O, hd', ok, hto, sep, aux_sym_7136, hex, hB⟩ := hl m₀ l Y Λ lp aux_sym_9989 (by omega)
  obtain ⟨M, v', M0, hM1, hM⟩ := hQ.2 l Y Λ lp (by omega) (by omega)
  replace hM1 : M ≤ 2 ^ b := hM1.trans (Nat.pow_le_pow_right two_pos
    ((Nat.pow_le_pow_left (show P + Y ≤ aux_sym_4598 n c2 X + Y by omega) c₁).trans (by omega)))
  obtain ⟨B, hBc, sat, hB⟩ := hB v'
  obtain ⟨hx, fd, hN⟩ := hH L I T ξ _ X Z aux_sym_6025 N m₀ l Y Λ G hd'.mod aux_sym_5471 ok
  have hF := hc _ (hN.trans ((Nat.mul_le_mul (Nat.le_add_right X b) (Nat.pow_le_pow_left (show Y ≤ X + b by omega) 2)).trans_eq
    (pow_succ' _ 2).symm))
  have aux_sym_3759 : 0 < Module.finrank (AuxNs187 T) (G.K T ξ) := Module.finrank_pos
  have aux_sym_5737 : 0 < (X + b) ^ (aux_sym_10146 + 1) := pow_pos (by omega) _
  have aux_sym_4170 : X + b ≤ (X + b) ^ (aux_sym_10146 + 1) := Nat.le_self_pow (by omega) _
  have aux_sym_10278 : (X + Y) ^ aux_sym_10146 ≤ (X + b) ^ (aux_sym_10146 + 1) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  have un : ∀ (E : IntermediateField (AuxNs187 T) L) (j : ℕ) a, (N : L) ^ j * a ∈ E ↔ a ∈ E := fun E j a => ⟨fun h => by
    have := mul_mem (inv_mem (pow_mem (natCast_mem E N) j)) h
    rwa [inv_mul_cancel_left₀ (pow_ne_zero j (Nat.cast_ne_zero.2 hd'.mod.pos.ne'))] at this, mul_mem (pow_mem (natCast_mem E N) j)⟩
  have aux_sym_6682 := IntermediateField.subset_adjoin (AuxNs187 T) (E := L)
  obtain ⟨ψ, aux_sym_2052, hψ, h_step_13476⟩ := h_step_34477 L T hd'.mod.basis (Fin m ⊕ Bool × Λ.A)
    (Sum.elim (fun i => N ^ 1 * ξ i) fun p => N ^ Y * G.U p.1 p.2) ((X + b) ^ (aux_sym_10146 + 1)) (X ^ c2) _ _ _ J O (G.K T ξ) B
    (le_antisymm (IntermediateField.adjoin_le_iff.2 (by
        rintro _ ((⟨i, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
        exacts [(un _ 1 _).1 (aux_sym_6682 _ ⟨.inl i, rfl⟩), (un _ Y _).1 (aux_sym_6682 _ ⟨.inr (false, a), rfl⟩), (un _ Y _).1 (aux_sym_6682 _ ⟨.inr (true, a), rfl⟩)]))
      (IntermediateField.adjoin_le_iff.2 (by
        rintro _ ⟨i | ⟨_ | _, a⟩, rfl⟩
        exacts [(un _ 1 _).2 (aux_sym_6682 _ (.inl (.inl ⟨i, rfl⟩))), (un _ Y _).2 (aux_sym_6682 _ (.inl (.inr ⟨a, rfl⟩))), (un _ Y _).2 (aux_sym_6682 _ (.inr ⟨a, rfl⟩))])))
    rfl (le_trans (by
      have := Nat.mul_le_mul_left m₀ Λ.card.1
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega) Nat.lt_two_pow_self.le)
    (by
      rintro (i | p)
      · rw [Sum.elim_inl, pow_one]
        exact (hd'.mod.hs i).mono (by omega) (pow_le_pow_right₀ one_le_two (by omega))
      · exact (hx p.1 p.2).mono aux_sym_10278 (pow_le_pow_right₀ one_le_two aux_sym_10278)) aux_sym_5952 h_step_27322 sep aux_sym_7136 sat (aux_lt_lem_703 aux_sym_3759 aux_sym_5737 hBc)
  clear hc aux_sym_4170 aux_sym_10278
  have aux_sym_8921 : aux_sym_377 T (ψ : L) ≤ Module.finrank (AuxNs187 T) (G.K T ξ) := aux_sym_2988 _ ψ
  generalize Module.finrank (AuxNs187 T) (G.K T ξ) = N₁ at hF aux_sym_3759 hψ h_step_13476 aux_sym_8921
  generalize (X + b) ^ (aux_sym_10146 + 1) = W at hF aux_sym_5737 hψ h_step_13476
  have aux_sym_1682 : (n + 1) * (N₁ * W) + 2 * N₁ * W = (n + 3) * (N₁ * W) := by ring
  have aux_sym_8077 : N₁ * W * aux_sym_10732 n X = X * ((n + 3) * (N₁ * W)) * X := by unfold aux_sym_10732; ring
  rw [aux_sym_1682] at hψ
  change aux_sym_4240 T (ψ : L) _ (2 ^ aux_sym_9634 n aux_sym_4544 X W N₁) at hψ
  rw [aux_sym_8077] at h_step_13476
  unfold aux_sym_5389 at hF
  have aux_sym_1531 : 0 < (n + 3) * (N₁ * W) := by positivity
  generalize (n + 3) * (N₁ * W) = D at hF hψ h_step_13476 aux_sym_1531
  generalize aux_sym_9634 n aux_sym_4544 X W N₁ = E at hF hψ
  have x0 : val aux_sym_6025 (ψ : L) ≠ 0 := fun e => aux_sym_2052 (Subtype.ext
    (hST _ L T hd'.mod.basis ℂ aux_sym_6025 ψ D E N₁ Z hd'.mod.indep hψ aux_sym_8921 (by omega) (by omega) e))
  have aux_sym_10729 : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  obtain ⟨v1, v2, v3⟩ := h_step_3885 m _ L _ X Z T ξ aux_sym_6025 N ψ D _ hd'.mod aux_sym_10729 hψ
  obtain ⟨Q, -, hT⟩ := hd'.div
  have main := h_step_12279 k (Fin m) y (y I.z) (val aux_sym_6025 ψ) (X * D) (X * D * X) (2 ^ E * 2 ^ (X * D))
    (𝒬.filter fun p => ¬ p ∣ N * M) x0
    (v1 fun i => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap (A := ℂ))
    (one_le_mul_of_one_le_of_one_le aux_sym_10729 (one_le_pow₀ one_le_two)) v2 v3 (by
      intro p hp
      obtain ⟨hp, aux_sym_1137⟩ := Finset.mem_filter.1 hp
      obtain ⟨pp, wp, aux_sym_10634, wz⟩ := hQ.1 p hp
      refine ⟨pp, w p, wp, wz, fun O' e => ?_⟩
      rw [← e] at wp aux_sym_10634
      have aux_sym_8466 := aux_eq_lem_14526 O' (by simpa using (comap_iff_of_ring_hom_lem_22 _ O' _).1 wp) pp fun h : p ∣ N => aux_sym_1137 (h.mul_right _)
      obtain ⟨F, _, le, hE⟩ := aux_lem_31812 aux_sym_4629 hd'.mod ok hto aux_sym_8466 (fun f a => rel f (a.mono aux_sym_4627 (pow_le_pow_right₀ one_le_two aux_sym_4627))) _
        (hM p hp (fun h => aux_sym_1137 (h.mul_left _)) O' e)
      refine h_step_11193 m n L _ X Z T ξ aux_sym_6025 N I.z Q F O O' ψ _ hd'.mod hT (le (aux_sym_6682 _ (.inl (.inl ⟨_, rfl⟩)))) (le ψ.2) hψ.1 aux_sym_7136 aux_sym_8466 aux_sym_10634
        fun σ h1 h2 => h_step_13476 _ (hB σ h1 (hE _ (fun i => ?_) h2 fun ht => hex ht σ h1))
      simpa [aux_sym_1037] using (of_alg_hom_lem_118 aux_sym_7136 σ (MvPolynomial.X i)).1)
  have aux_sym_1247 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have aux_sym_5417 : Real.log (2 ^ E * 2 ^ (X * D)) ≤ (E + X * D : ℕ) := by
    rw [← pow_add, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) aux_sym_1247
  have hb : (Module.finrank ℚ k : ℝ) * Real.log (2 ^ E * 2 ^ (X * D)) ≤ (X * (E + X * D) : ℕ) := by
    rw [Nat.cast_mul X]
    exact (mul_le_mul_of_nonneg_left aux_sym_5417 (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) (Nat.cast_nonneg _))
  have s1 := aux_le_lem_10673 (a := (X * D : ℕ)) (X := X) (b := (X * (E + X * D) : ℕ))
    (Nat.one_le_cast.2 (Nat.mul_pos (by omega) aux_sym_1531)) (Nat.one_le_cast.2 (by omega)) (Nat.cast_nonneg _)
    ((Nat.cast_mul (α := ℝ) (X * D) X ▸ main).trans (add_le_add_left hb _))
  have s2 := log_sum_le_lem_75 (𝒬.filter fun p => p ∣ N * M) (Nat.mul_pos hd'.mod.pos M0) fun p hp =>
    ⟨(hQ.1 p (Finset.mem_filter.1 hp).1).1, (Finset.mem_filter.1 hp).2⟩
  have aux_sym_7098 := log_le_lem_728 (a := X + b) (Nat.mul_pos hd'.mod.pos M0)
    (by rw [pow_add]; exact Nat.mul_le_mul hd'.mod.le hM1)
  have aux_sym_9858 : ((X * (E + X * D) : ℕ) : ℝ) + (X + b : ℕ) ≤ (X : ℝ) ^ c := by
    have : X * (E + X * D) + (X + b) ≤ X ^ c := by omega
    exact_mod_cast this
  rw [← Finset.sum_filter_add_sum_filter_not 𝒬 fun p => p ∣ N * M]
  linarith
theorem aux_lem_21200 : aux_sym_4729.H.auxDef_12563 := by
  intro h2 h_step_34477 hST h_step_25021 h_step_11193 h_step_3885 h_step_12279 aux_sym_4629 aux_sym_6922 aut h_step_47016 D K ζ aux_sym_6930 m₀ m c₁ aux_sym_7755 aux_sym_3389 aux_sym_8407 aux_sym_6691 aux_sym_10448
  have aux_sym_8675 := aux_sym_7755.aux_sym_9322.aux_sym_7269
  choose! cn hC aux_sym_7077 using fun n (h : n < m) => aux_lem_716 K aux_sym_8675 h_step_34477 hST h_step_11193 h_step_3885 h_step_12279 aux_sym_4629 aux_sym_6922 aut aux_sym_7755.aux_sym_9820 m₀ m c₁ n aux_sym_3389 aux_sym_8407 aux_sym_6691 (h.le.trans aux_sym_8407)
    (h_step_47016 D K ζ aux_sym_6930 m n aux_sym_7755 aux_sym_8407 (h.le.trans aux_sym_8407)) aux_sym_10448
  obtain ⟨c1, aux_sym_1323, hR⟩ := aux_lem_32968 K aux_sym_8675 h_step_25021 m aux_sym_8407 (le_self_add.trans aux_sym_7755.aux_sym_7755.2.1)
  obtain ⟨C, q, aux_sym_9197, hC⟩ : ∃ C ≤ aux_sym_4729.A 261 aux_sym_6930, c1 ≤ C ∧ ∀ n < m, cn n ≤ C := ⟨_, le_rfl, aux_sym_4729.AuxNs4961.up aux_sym_1323, hC⟩
  obtain ⟨C', q', h2⟩ := aux_sym_4729.AuxNs4961.aux_decl_311 (i := 266) (aux_sym_4729.H.aux_decl_580 (h2 m C _ (aux_sym_4729.AuxNs4961.aux_sym_7269 aux_sym_8675) (aux_sym_4729.AuxNs4961.aux_sym_151 aux_sym_8407) q))
  refine ⟨C' * (C + 1), by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675,
    fun I x k _ y U N P v 𝒬 w hat his hz aux_sym_5150 hpr aux_sym_3199 hk hN hQ => ?_⟩
  have h0 := Height.logHeight_nonneg fun o : Option (Fin m) => o.elim 1 y
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  rcases h2 ℂ (fun i => y i) I.z P (fun e => hz (Subtype.ext e)) aux_sym_3199 with ⟨G, Q, aux_sym_4746, hG, e⟩ |
    ⟨n, X, L, _, _, _, T, ξ, ev, N', nm, aux_sym_4627, aux_sym_8566, mod, aux_sym_2075⟩
  · right
    have e' : (G : k) = y I.z * MvPolynomial.aeval y Q := by
      apply (algebraMap k ℂ).injective
      rw [map_intCast, map_mul, e]
      congr 1
      exact (MvPolynomial.comp_aeval_apply y (algebraMap k ℂ).toIntAlgHom Q).symm
    have aux_sym_10825 : 0 < G.natAbs := Int.natAbs_pos.2 aux_sym_4746
    have s1 := log_sum_le_lem_75 𝒬 aux_sym_10825 fun p hp => by
      obtain ⟨pp, wp, aux_sym_10634, wz⟩ := hQ.1 p hp
      generalize w p = w at wp aux_sym_10634 wz
      refine ⟨pp, by_contra fun hn => ?_⟩
      have a1 := aux_eq_lem_14526 w wp pp hn
      have a2 : w.valuation (G : k) < 1 := by
        rw [e', map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((w.valuation_le_one_iff _).2 (aux_sym_8037 w aux_sym_10634 Q))) wz
      rcases Int.natAbs_eq G with h | h <;> rw [h] at a2 <;> simp only [Int.cast_neg, Int.cast_natCast,
        Valuation.map_neg, a1, lt_self_iff_false] at a2
    have s2 := log_le_lem_728 (a := P ^ C') aux_sym_10825 (by rw [Int.abs_eq_natAbs] at hG; exact_mod_cast hG)
    have aux_sym_7098 : ((P ^ C' : ℕ) : ℝ) ≤ (P : ℝ) ^ (C' * (C + 1)) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    have := div_nonneg h0 P0.le
    linarith
  have aux_sym_5471 : 2 ≤ X := aux_sym_3199.trans aux_sym_4627
  have up : ∀ a ≤ C, X ^ a ≤ X ^ C := fun a ha => Nat.pow_le_pow_right (by omega) ha
  have top : (X : ℝ) ^ cn n ≤ (P : ℝ) ^ (C' * (C + 1)) := by
    have : X ^ cn n ≤ P ^ (C' * (C + 1)) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_right (by omega) ((hC n nm).trans (Nat.le_succ C))).trans (Nat.pow_le_pow_left aux_sym_8566 _)
    exact_mod_cast this
  obtain ⟨r1, r2⟩ := hR _ L _ X _ T ξ ev N' I mod aux_sym_5471 (up _ aux_sym_9197)
  rcases aux_sym_7077 n nm L I x k y P X (X ^ C) T ξ ev N' U N v 𝒬 w ⟨aux_sym_5471, mod, aux_sym_2075, hat, r2 (aux_sym_8552 (algebraMap k ℂ) his aux_sym_4627)⟩
    (up _ (hC n nm)) hz aux_sym_5150 hpr (hk.trans aux_sym_4627) (hN.trans (Nat.pow_le_pow_right two_pos aux_sym_4627)) aux_sym_4627 r1 hQ with h | h
  · exact .inl (aux_lem_9130 h top)
  · exact .inr (h.trans (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 aux_sym_4627)) top))
end aux_sym_6671.H.U
