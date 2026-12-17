import Proofs.MvPolynomial.MvpolyPolyRingHom88
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe11

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace aux_sym_4729.AuxNs2420
open MvPolynomial aux_sym_9078.aux_sym_3096.aux_sym_787 aux_sym_6671.H aux_sym_6671.H.AuxNs6496
open aux_sym_3620 hiding aux_sym_2248
open aux_sym_9078.aux_sym_3096 hiding aux_sym_5800 aux_sym_5629 mvpoly_aeval_eq_lem_44 mem_of_mvpoly_lem_2
attribute [local irreducible] aux_sym_3620.E

theorem ring_hom_complex_le_lem_4 : ∀ (m k : ℕ) (S : Fin m → ℂ) (P : ℕ), aux_sym_3620.aux_sym_6058 P → ∃ (r X : ℕ) (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L)
    (T : Fin r → L) (ξ : Fin m → L) (ev : aux_sym_4464 T →+* ℂ) (N : ℕ), r ≤ m ∧ P ≤ X ∧ X ≤ E ((k + m + 2) * m) P ∧
      AuxNs400 S X (E k X) T ξ ev N := by
  obtain ⟨e, b₀, st⟩ := aux_lem_8764 aux_sym_2249.aux_decl_233 AuxNs366.aux_sym_4519 AuxNs4558.aux_sym_284 AuxNs366.aux_lem_294
  intro m
  induction m with
  | zero =>
    intro k S P hP
    obtain ⟨L, _, _, _, T, ev, M⟩ := aux_sym_7162 AuxNs4558.aux_sym_284 S (Z := E k P) (show 2 ≤ P by have := aux_sym_1136 hP; omega) fun f _ hf => by
      rw [eq_C_of_isEmpty f] at hf ⊢
      rw [show f.coeff 0 = 0 by simpa using hf, map_zero]
    exact ⟨0, P, L, _, _, inferInstance, T, T, ev, 1, le_rfl, le_rfl, aux_le_lem_6896 _ _, M⟩
  | succ m ih =>
    intro k S P hP
    by_cases h : Indep S (E k P)
    · obtain ⟨L, _, _, _, T, ev, M⟩ := aux_sym_7162 AuxNs4558.aux_sym_284 S (show 2 ≤ P by have := aux_sym_1136 hP; omega) h
      exact ⟨m + 1, P, L, _, _, inferInstance, T, T, ev, 1, le_rfl, le_rfl, aux_le_lem_6896 _ _, M⟩
    unfold Indep at h
    push Not at h
    obtain ⟨f, hf, e0, aux_sym_1305⟩ := h
    obtain ⟨S', st⟩ := st m ℂ S f _ aux_sym_1305 hf e0
    obtain ⟨r, X, L, _, _, _, T, aux_sym_444, ev, N, aux_sym_5985, aux_sym_4627, aux_sym_8566, M⟩ := ih (k + 1) S' (E 1 (E k P)) ((hP.E k).E 1)
    have hX := ((hP.E k).E 1).mono aux_sym_4627
    obtain ⟨h_step_11141, ξ, N', M'⟩ := st _ L T aux_sym_444 ev N X _ (by have := aux_sym_1136 hX; omega) (le_trans (aux_decl_150 (hP.E k)) aux_sym_4627) M
    have aux_sym_4936 : e ≤ X := b₀.trans (le_trans (by norm_num) hX)
    have l : X ^ e ≤ E 1 X := aux_decl_150 hX
    refine ⟨r, X ^ e, L, _, _, inferInstance, T, ξ, ev, N', by omega, ((aux_le_lem_6896 k P).trans (aux_le_lem_6896 1 _)).trans (aux_sym_4627.trans h_step_11141),
      l.trans ((aux_le_lem_7464 1 aux_sym_8566).trans ?_), {M' with indep := aux_lem_28818 M'.indep ((aux_le_lem_7464 k l).trans_eq (aux_eq_lem_9873 _ _ _))}⟩
    simp only [aux_eq_lem_9873]
    exact aux_le_lem_9176 (by nlinarith) P

variable {σ L : Type} [Field L] {T : σ → L} {X Y : ℕ} {z : L}
theorem aux_sym_8505 (h : aux_sym_1701 X z) (l : X ≤ Y) : aux_sym_1701 Y z :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).trans (Nat.cast_le.2 l), h.2.2.2⟩
theorem aux_ne_zero_lem_1063 (T : σ → L) (hX : aux_sym_3620.aux_sym_6058 X) (h : aux_sym_1701 X z) : ∃ c : ℤ, c ≠ 0 ∧ c.natAbs ≤ X ∧ aux_sym_10453 T (c * z) (E 1 X) := by
  obtain ⟨P, P0, d, h, e⟩ := h
  replace h : ∀ k, (P.coeff k).natAbs ≤ X := fun k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (h k))
  have := lead (T := T) (a := z) hX (q := P.map C) (Polynomial.natDegree_map_le.trans d) (fun k => by
    rw [Polynomial.coeff_map]; exact aux_lem_6345 (h k)) (by
    rw [Polynomial.eval₂_map, ← e, Polynomial.aeval_def]; congr 1; exact RingHom.ext_int _ _)
  rw [Polynomial.leadingCoeff_map_of_injective (C_injective _ _), eq_intCast, map_intCast] at this
  exact ⟨_, Polynomial.leadingCoeff_ne_zero.2 P0, h _, this⟩
theorem aux_lem_8133 {μ : σ →₀ ℕ} (h : μ.sum (fun _ e => e) ≤ Y) : aux_sym_787.AuxNs30 (monomial μ (1 : ℤ)) Y := fun t ρ u v => by
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod, norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (norm_pow _ _).trans_le
    (pow_le_pow_left₀ (norm_nonneg _) (v i) _)).trans ?_
  rw [Finset.prod_pow_eq_pow_sum]
  exact (pow_le_pow_right₀ u h).trans (le_mul_of_one_le_left (by positivity) (aux_le_lem_8195 _))
variable [CharZero L] [IsAlgClosed L]
theorem eq_of_ring_hom_complex_lem_93 (j : L →+* ℂ) {z : ℂ} (h : aux_sym_1701 X z) : ∃ y, j y = z ∧ aux_sym_1701 X y ∧ IsAlgebraic ℚ y := by
  obtain ⟨P, P0, d, h, e⟩ := h
  obtain ⟨y, rfl⟩ := (IsAlgClosed.splits (P.map (Int.castRingHom L))).mem_range_of_isRoot
    ((Polynomial.map_ne_zero_iff Int.cast_injective).2 P0) (show ((P.map (Int.castRingHom L)).map j).IsRoot z by
      rw [Polynomial.map_map, Polynomial.IsRoot, Polynomial.eval_map, ← e, Polynomial.aeval_def]; congr 1; exact RingHom.ext_int _ _)
  have : Polynomial.aeval y P = 0 := j.injective (by rw [map_zero, ← e]; exact (Polynomial.aeval_algHom_apply j.toIntAlgHom y P).symm)
  exact ⟨y, rfl, ⟨P, P0, d, h, this⟩, IsAlgebraic.extendScalars (R := ℤ) Int.cast_injective ⟨P, P0, this⟩⟩
theorem aux_sym_6622 {n : ℕ} {T : Fin n → L} (hT : IsTranscendenceBasis ℚ T) (pt : aux_sym_4464 T →+* ℂ) :
    ∃ j : L →+* ℂ, ∀ a, IsAlgebraic ℚ a → j a = val pt a := by
  obtain ⟨t, ht⟩ := (aux_sym_9078.F.aux_lem_3728 ⊥ (Cardinal.mk_le_aleph0_iff.1 (Subfield.closure_empty (K := ℂ) ▸
    (Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl)))).2 n
  obtain ⟨j, -⟩ := aux_sym_240 hT (ht.restrictScalars (R := ℚ) (algebraMap ℚ _).injective)
  have := U.aux_sym_4293 hT
  let B := (algebraicClosure ℚ L).toSubfield
  have hB : ∀ a : B, B.subtype a ∈ aux_sym_4464 T := fun a => aux_iff_lem_386.2 fun O _ q =>
    (aux_sym_10118 (algebraMap ℚ L)).1 (mem_algebraicClosure_iff.1 a.2).isIntegral O q
  let e := RingEquiv.ofBijective _ (j.comp B.subtype).rangeRestrictField_bijective
  obtain ⟨s, hs⟩ := (aux_sym_9078.F.aux_lem_3728 (j.comp B.subtype).fieldRange (Set.countable_range (j.comp B.subtype)).to_subtype).1
    ((pt.comp (B.subtype.codRestrict _ hB)).comp e.symm.toRingHom)
  exact ⟨s.toRingHom.comp j, fun a h => (hs (e ⟨a, mem_algebraicClosure_iff.2 h⟩)).trans
    ((congrArg (pt.comp (B.subtype.codRestrict _ hB)) (e.symm_apply_apply _)).trans
      (aux_lem_9595 pt (hB ⟨a, mem_algebraicClosure_iff.2 h⟩)).symm)⟩

section
variable {n Z : ℕ} {T : Fin n → L} {ev : aux_sym_4464 T →+* ℂ}
theorem aux_lem_22422 (aux_sym_5944 : aux_sym_3620.aux_sym_6058 Z) (ind : Indep (fun j => val ev (T j)) (E 1 Z)) (a : L) (h : aux_sym_10453 T a Z) (z : val ev a = 0) : a = 0 :=
  by_contra fun a0 => by
    obtain ⟨F, aux_sym_849, aux_sym_5369, aux_sym_4354⟩ := aux_sym_148 (T := T) aux_sym_5944 {a} (le_trans (by simp) (aux_sym_1136 aux_sym_5944)) (by simpa using h)
    exact aux_sym_849 (ind F aux_sym_5369 (by rw [← aux_sym_10227 ev (aux_sym_1568 T), ← div_mul_cancel₀ (aeval T F) a0]; exact
      (aux_lem_585 ev (aux_mem_lem_2043 (aux_sym_4354   a (Finset.mem_singleton_self a)).aux_decl_318) (aux_mem_lem_2043 h.aux_decl_318)).trans (by rw [z, mul_zero])))
theorem aux_sym_110 (aux_sym_5944 : aux_sym_3620.aux_sym_6058 Z) (gp : ∀ a, aux_sym_10453 T a (E 1 Z) → val ev a = 0 → a = 0) {τ : Type} [Fintype τ] {w : τ → L} {ν : ℕ}
    {f : MvPolynomial τ ℤ} (a : Fintype.card τ ≤ Z) (b : 0 < ν) (c : ν ≤ Z) (d : ∀ i, aux_sym_10453 T (ν * w i) Z) (g : aux_sym_787.AuxNs30 f Z)
    (z : aeval (fun i => val ev (w i)) f = 0) : aeval w f = 0 := by
  have q : ∀ i, w i ∈ aux_sym_4464 T := fun i => aux_mem_lem_304 b (aux_mem_lem_2043 (d i).aux_decl_318)
  exact (mul_eq_zero.1 (gp _ (aux_sym_1110 _ τ L T w _ _ ν aux_sym_5944 a b c d (aeval_lem_75 aux_sym_5944 g)) (by
    rw [aux_lem_585 ev (pow_mem (natCast_mem _ _) _) (aux_sym_8037 _ q f), aux_sym_10227 ev q, z, mul_zero]))).resolve_left
      (pow_ne_zero _ (Nat.cast_ne_zero.2 b.ne'))
theorem aux_lem_171 {κ : Type} [Fintype κ] {P : MvPolynomial κ ℂ} (h : P.totalDegree ≤ X) : P.support.card ≤ (X + 1) ^ Fintype.card κ := by
  classical
  exact (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.range (X + 1)) (fun μ : κ →₀ ℕ => (μ : κ → ℕ))
    (fun μ m => Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le ((monomial_le_degreeOf i m).trans
      ((degreeOf_le_totalDegree P i).trans h)))) fun _ _ _ _ e => DFunLike.coe_injective e).trans_eq (by simp)
theorem aux_lem_20933 (hX : aux_sym_3620.aux_sym_6058 X) {N : ℕ} (aux_sym_3759 : 0 < N) (aux_sym_5277 : N * X.factorial ≤ E 1 X) (h : aux_sym_1701 X z) :
    aux_sym_10453 T ((N * X.factorial : ℕ) * z) (E 1 (E 1 (E 1 X))) := by
  obtain ⟨c, c0, c1, c2⟩ := aux_ne_zero_lem_1063 T hX h
  obtain ⟨d, hd⟩ := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 ((Nat.dvd_factorial (Int.natAbs_pos.2 c0) c1).mul_left N))
  have := c2.aux_sym_378 (hX.E 1) c2 d 0 (le_trans (Nat.le_of_dvd (mul_pos aux_sym_3759 X.factorial_pos)
    (Int.natCast_dvd_natCast.1 (Int.natAbs_dvd.2 (Dvd.intro_left c hd.symm)))) aux_sym_5277) (Nat.zero_le _)
  rwa [Int.cast_zero, zero_mul, sub_zero, ← mul_assoc, ← Int.cast_mul, mul_comm d, ← hd, Int.cast_natCast] at this
theorem aux_sym_8739 (hX : aux_sym_3620.aux_sym_6058 X) {κ : Type} [Fintype κ] (aux_sym_8599 : Fintype.card κ ≤ X) {ξ : κ → L} {N : ℕ} (aux_sym_3759 : 0 < N) (aux_sym_10678 : N ≤ X)
    (int : ∀ i, aux_sym_10453 T (N * ξ i) X) (gp : ∀ a, aux_sym_10453 T a (E 1 (E 1 (E 1 (E 1 X)))) → val ev a = 0 → a = 0) {j : L →+* ℂ}
    (hj : ∀ a, IsAlgebraic ℚ a → j a = val ev a) {P : MvPolynomial κ ℂ} (hP : AuxNs30 X P) (z : eval (fun i => val ev (ξ i)) P = 0) :
    eval (fun i => j (ξ i)) P = 0 := by
  have aux_sym_5277 : N * X.factorial ≤ E 1 X := aux_decl_150 hX
  have f1 : X.factorial ≤ E 1 X := aux_decl_150 hX
  have c1 : Fintype.card κ + (X + 1) ^ Fintype.card κ ≤ E 1 X := aux_decl_150 hX
  have l1 := aux_le_lem_6896 1 X
  have c2 : E 1 X + (1 + X) ≤ E 1 (E 1 X) := aux_decl_150 (hX.E 1)
  have aux_sym_2187 := aux_le_lem_6896 1 (E 1 (E 1 X))
  have cs := aux_lem_171 hP.1
  choose y aux_sym_2778 y2 h_step_28263 using fun μ => eq_of_ring_hom_complex_lem_93 j (hP.2 μ)
  obtain ⟨f, f2, v⟩ : ∃ f : MvPolynomial (κ ⊕ P.support) ℤ, aux_sym_787.AuxNs30 f (E 1 X + (1 + X)) ∧ ∀ φ : L → ℂ, (∀ μ, φ (y μ) = P.coeff μ) →
      aeval (fun i => φ (Sum.elim ξ (fun μ : P.support => y μ.1) i)) f = eval (fun i => φ (ξ i)) P :=
    ⟨∑ μ : P.support, MvPolynomial.X (.inr μ) * rename .inl (monomial μ.1 (1 : ℤ)), sum_of_card_lem_2 (fun μ _ =>
      aux_lem_8308 (aux_sym_10128 _) (aux_lem_27216 _ (aux_lem_8133 ((le_totalDegree μ.2).trans hP.1)))) (by
        rw [Finset.card_univ, Fintype.card_coe]; exact le_trans (by omega) Nat.lt_two_pow_self.le), fun φ h => by
      rw [eval_eq, map_sum, ← Finset.sum_coe_sort P.support]
      exact Finset.sum_congr rfl fun μ _ => by simp [aeval_rename, aeval_monomial, h, Finsupp.prod]⟩
  have := aux_sym_110 (((hX.E 1).E 1).E 1) gp (w := Sum.elim ξ fun μ : P.support => y μ.1) (f := f)
    (by rw [Fintype.card_sum, Fintype.card_coe]; omega) (mul_pos aux_sym_3759 X.factorial_pos) (by omega) (Sum.forall.2 ⟨fun i => by
      rw [Nat.cast_mul, mul_right_comm]
      exact (((int i).up 1).mul (hX.E 1) (aux_lem_33357 (hX.E 1) f1)).up 1, fun μ => aux_lem_20933 hX aux_sym_3759 aux_sym_5277 (y2 μ)⟩) (aux_sym_2248 f2 (c2.trans aux_sym_2187))
    ((v _ fun μ => (hj _ (h_step_28263 μ)).symm.trans (aux_sym_2778 μ)).trans z)
  rw [← v j aux_sym_2778, ← AuxNs991.aeval_eq_of_ring_hom_lem_2, this, map_zero]
end

theorem aux_lem_17504 {c : ℤ} (h : |c| ≤ 1) (l : 1 ≤ Y) : aux_sym_1701 Y (c : ℂ) := aux_sym_8505 ⟨Polynomial.X - Polynomial.C c, Polynomial.X_sub_C_ne_zero c,
  (Polynomial.natDegree_X_sub_C c).le, fun i => by
    rcases i with _ | _ | i <;> simp [Polynomial.coeff_X, Polynomial.coeff_C, h, -eq_intCast], by simp⟩ l
theorem of_mvpoly_complex_lem_25 {τ : Type} {e : σ → τ} (inj : Function.Injective e) {P : MvPolynomial σ ℂ} (h : AuxNs30 Y P) (l : 1 ≤ Y) : AuxNs30 Y (rename e P) :=
  ⟨(totalDegree_rename_le _ _).trans h.1, fun m => by
    by_cases q : ∃ u, Finsupp.mapDomain e u = m
    · obtain ⟨u, rfl⟩ := q
      rw [coeff_rename_mapDomain e inj]; exact h.2 u
    · rw [coeff_rename_eq_zero _ _ _ fun u hu => (q ⟨u, hu⟩).elim]
      simpa using aux_lem_17504 (c := 0) (by simp) l⟩
variable {D : aux_sym_6671.AuxStruct54} {𝒞 : D.AuxNs171} {ζ : ℂ} {R Z : ℕ}
theorem AuxNs4690.mono {m c c' : ℕ} (h : AuxNs4690 𝒞 ζ m c) (l : c ≤ c') : AuxNs4690 𝒞 ζ m c' := fun p Y Λ y x a c₀ b => (h p Y Λ y x a c₀ b).imp
  fun _ h => ⟨h.1, h.2.1.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right (by omega) l)), h.2.2⟩
theorem aux_lem_20585 (h : aux_sym_3535 𝒞 ζ R) (l : R ≤ Y) {κ : Type} {s : κ → ℂ} {G : aux_sym_1905 κ} {pt} (g : AuxNs4035 s G pt Y Z) {e : Option (Fin (𝒞.r 3)) → κ}
    (inj : Function.Injective e) {x c₀} (hx : x ∈ D.X) (x0 : 𝒞.θ 3 x c₀ ≠ 0) (hs : ∀ o, s (e o) = o.elim ζ (aux_sym_9078.F.aux_sym_138 (𝒞.θ 3) c₀ x)) :
    ∃ p ∈ D.X, 𝒞.θ 3 p c₀ ≠ 0 ∧ ∀ o, G.j (G.ξ (e o)) = o.elim ζ (aux_sym_9078.F.aux_sym_138 (𝒞.θ 3) c₀ p) := by
  classical
  obtain ⟨-, r, z, h⟩ := h
  obtain ⟨𝓟, p1, p2⟩ := h c₀
  have aux_sym_6754 : 1 ≤ Y := by omega
  obtain ⟨U, u, t0⟩ := (𝒞.base 3 three_pos dvd_rfl).1.model.aux_sym_4076 x hx
  have t : ∀ c ∈ U, aux_sym_9078.F.aux_sym_138 (𝒞.θ 3) c₀ x c ≠ 0 := fun c m => div_ne_zero (Finset.prod_ne_zero_iff.1 t0 c m) x0
  obtain ⟨p, a, b, d⟩ := (p2 (fun c => G.j (G.ξ (e (some c)))) ⟨U, u, Finset.prod_ne_zero_iff.2 fun c m q => t c m
    ((hs (some c)).symm.trans (by rw [← g.ev, (map_eq_zero G.j).1 q, aux_sym_290]))⟩).1 fun P m => (eval_rename (e ∘ some) (fun i => G.j (G.ξ i)) P).symm.trans
      (g.alg _ (of_mvpoly_complex_lem_25 (inj.comp (Option.some_injective _)) ⟨(p1 P m).1.trans l, fun μ => aux_sym_8505 ((p1 P m).2 μ) l⟩ aux_sym_6754) (by
        rw [eval_rename, show s ∘ e ∘ some = _ from _root_.funext fun c => hs (some c)]
        exact (p2 _ ⟨U, u, Finset.prod_ne_zero_iff.2 t⟩).2 ⟨x, hx, x0, rfl⟩ P m))
  refine ⟨p, a, b, Option.forall.2 ⟨?_, fun c => (congrFun d c).symm⟩⟩
  have := g.alg (C ζ - MvPolynomial.X (e none)) ⟨(totalDegree_sub _ _).trans (by simpa using aux_sym_6754), fun m => by
    rw [coeff_sub, coeff_C, MvPolynomial.X, coeff_monomial]
    split_ifs with a b
    · exact absurd (b.trans a.symm) (by simp)
    · simpa using aux_sym_8505 z l
    · simpa using aux_lem_17504 (c := -1) (by simp) aux_sym_6754
    · simpa using aux_lem_17504 (c := 0) (by simp) aux_sym_6754⟩ (by simp [hs])
  rw [map_sub, eval_C, eval_X, sub_eq_zero] at this
  exact this.symm

end aux_sym_4729.AuxNs2420
