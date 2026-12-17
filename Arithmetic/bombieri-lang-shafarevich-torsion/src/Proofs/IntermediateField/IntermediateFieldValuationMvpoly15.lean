import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe5
import Proofs.MvPolynomial.MvpolyMatrixDetEq20
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly6
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixLe

set_option autoImplicit false
namespace AuxNs6005.P
end AuxNs6005.P
namespace AuxNs3345.P
open AuxNs6005 AuxNs6005.P AuxNs6005.P.AuxNs1895
variable [AuxNs51]
open MvPolynomial IntermediateField aux_sym_10583 AuxNs Matrix AuxNs5267 AuxNs3482 aux_sym_5167.V.aux_sym_7037
open Fintype (card)
attribute [local irreducible] AuxNs3482.aux_sym_8248
noncomputable section
namespace AuxNs1895
variable {L τ τ' : Type} [Field L] {g : ℕ}
theorem aux_lem_20710 {k : Type} [Field k] [Algebra k L] {y : τ → L} {a : L} {g' : ℕ} (h : aux_sym_3344 k g y a) (l : g ≤ g') : aux_sym_3344 k g' y a :=
  h.imp fun _ u => ⟨u.1, u.2.1.trans l, u.2.2⟩
theorem aux_lem_29893 {k : Type} [Field k] [Algebra k L] {y : τ → L} {y' : τ' → L} {a : L} (f : τ → τ') (i : f.Injective) (e : ∀ t, y' (f t) = y t)
    (h : aux_sym_3344 k g y a) : aux_sym_3344 k g y' a :=
  let ⟨_, p, d, z⟩ := h
  (aux_lem_11203 i e p z).imp fun _ u => ⟨u.1, u.2.1.trans d, u.2.2⟩
theorem aux_lem_10379 [CharZero L] {y : τ → L} {a : L} (h : aux_sym_9536 g y a) : aux_sym_3344 ℚ g y a :=
  let ⟨P, p, b, z⟩ := h
  ⟨MvPolynomial.map (algebraMap ℤ ℚ) P, (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int)).2 p,
    (Finset.sup_mono (support_map_subset _ _)).trans b.1, (MvPolynomial.aeval_map_algebraMap ℚ _ P).trans z⟩
theorem aeval_of_mvpoly_lem_4 (al : auxDef_9491) [CharZero L] [Fintype τ] [Fintype τ'] {y : τ → L} {w : τ' → L} (F : aux_sym_9203 ℚ g y w) (l : 1 ≤ g) {p : MvPolynomial τ' ℚ}
    (d : p.totalDegree ≤ g) : aux_sym_3344 ℚ (T 8 g) y (aeval w p) :=
  let ⟨P, a, b, c, e⟩ := aux_sym_68 d l w
  (al ℚ L τ τ' g y w F).1 P _ a b c e

variable {M κ δ k j G m : ℕ} {U : ℝ} {D : aux_sym_9860 M κ δ} (R : aux_sym_9034 D k j G U) [Algebra R.Ω L]
theorem aux_decl_187 {x : τ → Fin (M + 1) → L} (h : AuxNs292 R.I κ x) (i : τ) (n : ℕ) (H : AuxStruct153 M R.Ω) (p : H.IsHomogeneous n) : aeval (x i) H = 0 ↔ H ∈ R.I := by
  refine ⟨fun z => ?_, fun u => (h.1 i).1 u⟩
  have : R.I.IsPrime := by
    have := R.aux_sym_3431 R.Ω
    rwa [show MvPolynomial.map (algebraMap R.Ω R.Ω) = RingHom.id (AuxStruct153 M R.Ω) from RingHom.ext MvPolynomial.map_id, Ideal.map_id] at this
  obtain ⟨l, e⟩ := (h.1 i).2
  have t := h.2 {i}
  rw [Finset.card_singleton, one_mul, show {a | ∃ k ∈ ({i} : Finset _), ∃ j, a = x k j} = Set.range (x i) from Set.ext fun a => by
    simp [eq_comm]] at t
  have q : ∀ {n} {H : AuxStruct153 M R.Ω}, H.IsHomogeneous n → aeval (x i) H = 0 →
      aeval ((.X : Polynomial L) • (Polynomial.CAlgHom (R := R.Ω) ∘ x i)) H = 0 := fun p z => by
    rw [aux_sym_2504.N.aux_sym_4595 p, aux_sym_2504.N.aux_sym_5461, z, map_zero, mul_zero]
  refine aux_lem_22422 R.dim t _ (fun P u => ?_) (fun P => ?_) (j := l) (by simp [e]) (q p z)
  · rw [← sum_homogeneousComponent P, map_sum]
    exact Finset.sum_eq_zero fun d _ => q (homogeneousComponent_isHomogeneous d P) ((h.1 i).1 (R.hom P u d))
  · exact (comp_aeval_apply _ ((Polynomial.aeval (1 : L) : Polynomial L →ₐ[L] L).restrictScalars R.Ω) P).trans
      (congrArg (aeval · P) (funext fun _ => by simp))
theorem aux_sym_4658 {e : ℕ} (O : ValuationSubring L) (h : ∀ i, algebraMap R.Ω L (R.β i) ∈ O) (c : (Fin (M + 1) → Fin (e + 1)) → Fin R.s)
    (x : Fin (M + 1) → L) : O.valuation (aeval x (C.aux_sym_7649 (R.β ∘ c))) ≤ aux_sym_9734 O x ^ e := (alg_hom_aeval_eq_lem_19 (R.β ∘ c) x).symm ▸ aux_le_lem_5927 O (fun _ => h _) x
omit [Algebra R.Ω L] in
def aux_sym_425 : AuxNs5267.S.AuxStruct302 ℚ R.Ω := ⟨R.s, M, κ, δ, R.β, R.top, D.two, D.pos, R.I, R.hom, R.aux_sym_3431, R.dim, fun i => C.aux_sym_7649 (R.β ∘ R.f i),
  fun _ => aux_lem_32106 _, R.maps, fun L _ _ O x _ hO hx => by
    have δ0 := D.two
    refine le_antisymm (Finset.sup_le fun l _ => aux_sym_4658 R O hO _ x) ?_
    rcases eq_or_ne (aux_sym_9734 O x) 0 with h0 | h0
    · rw [h0, zero_pow (by omega)]; exact zero_le
    refine le_of_mul_le_mul_left ?_ (pow_pos (zero_lt_iff.2 h0) R.t)
    rw [← pow_add]
    refine AuxStruct286.aux_le_lem_4694 O x (· ^ (R.t + δ)) (zero_pow (by omega)) fun i => ?_
    have e : aeval x (X i ^ (R.t + δ) - ∑ l, C.aux_sym_7649 (R.β ∘ R.c i l) * C.aux_sym_7649 (R.β ∘ R.f l)) = 0 := hx (R.aux_sym_2907 i)
    rw [map_sub, map_pow, aeval_X, sub_eq_zero, map_sum] at e
    rw [← map_pow, e]
    refine Valuation.map_sum_le _ fun l _ => ?_
    rw [map_mul, map_mul]
    exact mul_le_mul' (aux_sym_4658 R O hO _ x) (AuxStruct286.aux_le_lem_3050 O (aux_sym_387 (fun i => C.aux_sym_7649 (R.β ∘ R.f i)) x) l)⟩
theorem wt (w ν : ℕ) (x : Fin m → Fin (M + 1) → L) : (fun O => max 1 (aux_sym_9734 O (algebraMap R.Ω L ∘ R.β)) ^ ((R.s + 1) * δ ^ ν) *
    ∏ i, aux_sym_9734 O ((aux_sym_387 (aux_sym_425 R).F)^[ν] (x i)) ^ w) = (aux_sym_9734 · (aux_sym_212 R w ν (Sum.elim (algebraMap R.Ω L ∘ R.β) x.uncurry))) := funext fun O => by
  rw [prod_lem_94, show aux_sym_387 (aux_sym_425 R).F = fun (x : Fin (M + 1) → L) l => aux_sym_403 ((algebraMap R.Ω L ∘ R.β) ∘ R.f l) x from
    funext fun x => funext fun l => alg_hom_aeval_eq_lem_19 _ x]
  rfl
omit [Algebra R.Ω L] in
def AuxNs236 {r : ℕ} (P : Fin r → AuxStruct153 M R.Ω) (w m ν : ℕ) : Prop := ∃ C : Matrix (Fin m → Fin r) (Fin m → Fin r) R.Ω, C.det ≠ 0 ∧
  ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra R.Ω L] [CharZero L] n aux_sym_4569 (y : Fin (n + 1) → L) (x : Fin m → Fin (M + 1) → L), AuxNs6671 ℚ aux_sym_4569 y →
    AuxNs292 R.I κ x → (∀ i, y i ∈ adjoin R.Ω (Set.range x.uncurry)) → ∃ η ∈ adjoin R.Ω (Set.range x.uncurry), η ≠ 0 ∧ ∀ J,
      aux_sym_8954 aux_sym_4569 (η * (C.map (algebraMap R.Ω L) *ᵥ aux_sym_4751 P x) J) (δ ^ ν) (aux_sym_9734 · (aux_sym_212 R w ν (Sum.elim (algebraMap R.Ω L ∘ R.β) x.uncurry)))
omit [Algebra R.Ω L] [Field L]
variable {r w ν : ℕ} {P Q : Fin r → AuxStruct153 M R.Ω}
theorem aux_sym_7737 {N N' : AuxStruct153 M R.Ω} {e e' : ℕ} (n : N ∉ R.I) (n' : N' ∉ R.I) (h : N.IsHomogeneous e) (h' : N'.IsHomogeneous e')
    {B : Matrix (Fin r) (Fin r) R.Ω} (d : B.det ≠ 0) (b : ∀ u, N' * P u - N * ∑ l, B u l • Q l ∈ R.I) (f : AuxNs236 R P w m ν) : AuxNs236 R Q w m ν := by
  obtain ⟨C, aux_sym_9486, f⟩ := f
  refine ⟨C * aux_sym_5630 m B, by rw [det_mul]; exact mul_ne_zero aux_sym_9486 (det_ne_zero_of_matrix_lem_12 d), fun L _ _ _ _ n₀ aux_sym_4569 y x c i u => ?_⟩
  obtain ⟨η, a, z, f⟩ := f L n₀ aux_sym_4569 y x c i u
  have aux_sym_8863 : ∀ s H, aeval (x s) H ∈ adjoin R.Ω (Set.range x.uncurry) := fun s => aux_sym_7320.aux_sym_8037 _ fun l => subset_adjoin _ _ ⟨(s, l), rfl⟩
  have z' := fun s => mt (aux_decl_187 R i s _ _ h').1 n'
  refine ⟨η * ∏ s, aeval (x s) N / aeval (x s) N', mul_mem a (prod_mem fun s _ => div_mem (aux_sym_8863 s N) (aux_sym_8863 s N')),
    mul_ne_zero z (Finset.prod_ne_zero_iff.2 fun s _ => div_ne_zero (mt (aux_decl_187 R i s _ _ h).1 n) (z' s)), fun J => ?_⟩
  have := aux_sym_6077 (p := fun s u => aeval (x s) (P u)) (q := fun s u => aeval (x s) (Q u)) (N := fun s => aeval (x s) N) (B := B) z' (fun s u => by
    have : aeval (x s) _ = 0 := (i.1 s).1 (b u)
    simpa only [map_sub, map_mul, map_sum, map_smul, sub_eq_zero] using this) C η J
  exact (congrArg (aux_sym_8954 aux_sym_4569 · _ _) this).mpr (f J)
theorem aux_sym_62 (al : auxDef_9491) (aux_sym_5923 : auxDef_9754) (l1 : M + δ ≤ k) (aux_sym_1247 : k ≤ j) (lw : w ≤ (M + 1) * (R.t + δ + 3)) (f : AuxNs236 R P w 1 0) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra R.Ω L) (x : Fin 1 → Fin (M + 1) → L) (h : L) (C : Matrix (Fin r) (Fin r) R.Ω) (P' : Fin r → AuxStruct153 M R.Ω),
      AuxNs292 R.I κ x ∧ h ≠ 0 ∧ C.det ≠ 0 ∧ ∀ u, (P' u).IsHomogeneous (T 43 j + 1) ∧ (∀ α, ∃ q : MvPolynomial (Fin R.s) ℚ,
        q.totalDegree ≤ T 43 j + 1 ∧ (P' u).coeff α = aeval R.β q) ∧ aeval (x 0) (P' u) = h * ∑ l, C u l • aeval (x 0) (P l) := by
  classical
  obtain ⟨C, aux_sym_9486, f⟩ := f
  obtain ⟨L, _, _, _, _, x, i, x1, tb, as, -⟩ := R.aux_sym_8060 1
  obtain ⟨n, hn⟩ : ∃ n, R.q + κ = n + 1 := ⟨R.q + κ - 1, by have := D.pos; omega⟩
  have ε : Fin (n + 1) ≃ Fin R.q ⊕ Fin κ := Fintype.equivOfCardEq (by simp [hn])
  have t1 := (isTranscendenceBasis_equiv ε).2 (aux_decl_33 R.top R.aux_sym_425.1 (fun l => (aux_lem_10379 (R.aux_sym_425.2.2 l)).imp fun _ u => ⟨u.1, u.2.2⟩) tb)
  obtain ⟨y, t1, aux_sym_2778⟩ : ∃ y : Fin (n + 1) → L, IsTranscendenceBasis ℚ y ∧ ∀ t, y (ε.symm t) =
      Sum.elim (algebraMap R.Ω L ∘ R.β ∘ R.S) (fun p : Fin κ => x 0 (R.e p.succ)) t := ⟨_, t1, fun t => congrArg _ (ε.apply_symm_apply t)⟩
  have h_step_28263 : ∀ p : L → Prop, (∀ l, p (x 0 l)) → (∀ l, p (algebraMap R.Ω L (R.β l))) → ∀ a, p (y a) := fun p u v a => by
    rw [← ε.symm_apply_apply a, aux_sym_2778]
    cases ε a
    exacts [v _, u _]
  have aux_sym_8863 : ∀ s l, x s l ∈ adjoin R.Ω (Set.range x.uncurry) := fun s l => subset_adjoin _ _ ⟨(s, l), rfl⟩
  choose aux_sym_4569 hD using fun a => aux_sym_7320.derivation_eq_lem_39 t1 fun b => if a = b then 1 else 0
  obtain ⟨η, a, z, f⟩ := f L n aux_sym_4569 y x ⟨t1, hD⟩ i (h_step_28263 (· ∈ adjoin R.Ω (Set.range x.uncurry)) (aux_sym_8863 0) fun _ => IntermediateField.algebraMap_mem _ _)
  have s1 := R.le
  have s2 : R.q ≤ R.s := by simpa using Fintype.card_le_of_embedding R.S
  have aux_sym_7098 : κ + 1 ≤ M + 1 := by simpa using Fintype.card_le_of_embedding R.e
  have u : ∀ i, ∀ a ≤ j + 9, a ≤ T i j := fun i a _ => AuxNs3345.P.aux_decl_148
  have n1 : card (Fin (n + 1)) ≤ T 2 j := ((Fintype.card_fin _).trans hn.symm).trans_le (aux_decl_728 (u 1 _ (by omega)) (u 1 _ (by omega)))
  have aux_sym_6544 : card (Fin R.s ⊕ Fin (M + 1)) ≤ T 2 j := aux_sym_8898 aux_sym_2132 aux_sym_2132
  have aux_sym_1186 : card (Option (Fin R.s) × (Fin 1 → Fin (M + 1))) ≤ T 2 j := aux_sym_3026 (card_option_le_lem_3 aux_sym_2132) (u 1 _ (by simp; omega))
  have aux_sym_9071 : (R.s + 1) * δ ^ 0 + w ≤ T 3 j := aux_decl_728 (u 2 _ (by rw [pow_zero]; omega)) (lw.trans (aux_decl_118 (u 1 _ (by omega))
    ((add_assoc _ _ _).trans_le (aux_decl_728 (u 0 _ (by omega)) (u 0 _ (by omega))))))
  have F : ∀ g, T 3 j ≤ g → aux_sym_9203 ℚ g y (Sum.elim (algebraMap R.Ω L ∘ R.β) (x 0)) := fun g l => by
    have l' := (aux_le_lem_4708 3 j).trans l
    refine ⟨t1.1, (aux_decl_728 n1 aux_sym_6544).trans l, fun b => aux_lem_29893 ε.symm ε.symm.injective aux_sym_2778 ?_⟩
    rcases b with b | b
    · obtain ⟨p, n, d, e⟩ := aux_lem_10379 (R.aux_sym_425.2.2 b)
      obtain ⟨q, n', d', e'⟩ := AuxNs6005.AuxNs1895.shift (y' := algebraMap R.Ω L ∘ R.β ∘ R.S) (algebraMap R.Ω L).toRatAlgHom (fun _ => ⟨0, by simp⟩) n e
      exact aux_lem_29893 (y := algebraMap R.Ω L ∘ R.β ∘ R.S) .inl Sum.inl_injective (fun _ => rfl) ⟨q, n', d'.trans (d.trans l'), e'⟩
    · exact aux_lem_20710 (aux_lem_10379 (as 0 b)) l'
  have ρ := (Fintype.equivFin (Option (Fin R.s) × (Fin 1 → Fin (M + 1)))).symm
  have F' : aux_sym_9203 ℚ (T 8 (T 3 j)) y (aux_sym_212 R w 0 (Sum.elim (algebraMap R.Ω L ∘ R.β) x.uncurry) ∘ ρ) := by
    refine ⟨t1.1, (aux_decl_728 n1 ((Fintype.card_fin _).trans_le aux_sym_1186)).trans (aux_le_lem_4708 _ _), fun l => ?_⟩
    obtain ⟨p, d, e⟩ := aux_sym_9322 (Ω := ℚ) (ρ l).1 ((ρ l).2 0) ((R.s + 1) * δ ^ 0) w (algebraMap R.Ω L ∘ R.β) (x 0)
    have := aeval_of_mvpoly_lem_4 al (F _ le_rfl) (u 3 1 (by omega)) (d.trans aux_sym_9071)
    rw [e] at this
    rw [Function.comp_apply, aux_sym_212, Fin.prod_univ_one]
    exact this
  obtain ⟨q, -, q0, k⟩ := aux_sym_5923 ℚ L n aux_sym_4569 y ⟨t1, hD⟩ _ _ _ _ _ (F _ (aux_le_lem_4708 _ _)) F' (Set.range_subset_iff.2
    (h_step_28263 (· ∈ Set.range (Sum.elim (algebraMap R.Ω L ∘ R.β) (x 0))) (fun l => ⟨.inr l, rfl⟩) fun l => ⟨.inl l, rfl⟩))
  simp only [aux_sym_7320.aux_eq_lem_11899] at k
  have mm : ∀ J, η * (C.map (algebraMap R.Ω L) *ᵥ aux_sym_4751 P x) J ∈ adjoin R.Ω (Set.range x.uncurry) := fun J => mul_mem a (sum_mem fun T _ =>
    mul_mem (IntermediateField.algebraMap_mem _ (C J T)) (prod_mem fun s _ => aux_sym_7320.aux_sym_8037 _ (aux_sym_8863 s) (P (T s))))
  choose p dp aux_sym_2 using fun u => k _ (aux_sym_7842 R.top x (mm fun _ => u)) (δ ^ 0) Nat.one_pos (f _)
  have aux_sym_9878 : T 30 (T 8 (T 3 j)) ≤ T 43 j + 1 := (aux_le_lem_10082 (k := 12) (aux_le_lem_10082 (k := 3) le_rfl)).trans (Nat.le_succ _)
  choose P' h1 h2 h3 using fun u => aux_sym_6613 R.β (x1 0) ((dp u).trans aux_sym_9878)
  obtain ⟨C', h_step_26183, e⟩ := aux_decl_215 aux_sym_9486 fun s l => aeval (x s) (P l)
  refine ⟨L, _, _, x, _, C', P', i, mul_ne_zero q0 z, h_step_26183, fun u => ⟨h1 u, h2 u, ?_⟩⟩
  rw [h3, ← aux_sym_2, mul_assoc, ← e]
  rfl
end AuxNs1895
open AuxNs1895

theorem aux_sym_8468 (ne : matrixDetAlgHomDef_5) (al : auxDef_9491) (aux_sym_5923 : auxDef_9754) : auxDef_6805 := fun M κ δ k j G U D R l1 aux_sym_1247 => by
  classical
  obtain ⟨A, w, lw, f⟩ : ∃ (A : AuxStruct17 R.I) (w : Fin 2 → ℕ), (∀ a, w a ≤ (M + 1) * (R.t + δ + 3)) ∧ ∀ a m ν, AuxNs236 R (A.P a) (w a) m ν := by
    obtain ⟨A, w, lw, f⟩ := ne R.Ω (aux_sym_425 R) R.t (fun i l => C.aux_sym_7649 (R.β ∘ R.c i l)) fun i => ⟨R.aux_sym_2907 i, fun _ => aux_lem_32106 _⟩
    refine ⟨A, w, lw, fun a m ν => (f a m ν).imp fun C h => ⟨h.1, fun L _ _ _ _ n aux_sym_4569 y x c i u => ?_⟩⟩
    rw [← AuxNs1895.wt]
    exact h.2 L n aux_sym_4569 y x c i u
  obtain ⟨L, _, _, x, h, C, P', i, h0, aux_sym_9486, p⟩ := aux_sym_62 R al aux_sym_5923 l1 aux_sym_1247 (lw 0) (f 0 1 0)
  obtain ⟨Q, hom, ind, mul, rfl, aux_sym_10991, N, n, N', n', hN, hN', b⟩ := swap (aux_decl_187 R i 0) A.hom A.ind A.mul A.ne (fun u => (p u).1) h0 aux_sym_9486
    fun u => (p u).2.2
  have c : ∀ a, A.r a ≤ T 46 j := fun a => ((Fintype.card_fin _).ge.trans (aux_sym_4293 (hom a) (ind a))).trans (aux_lem_7976 (j := 44)
    ((show _ ≤ T 43 j + 3 by have := a.2; omega).trans (aux_decl_728 le_rfl AuxNs3345.P.aux_decl_148)) aux_sym_2132)
  have d : T 43 j + 1 ≤ T 50 j := aux_decl_548 (aux_decl_728 le_rfl AuxNs3345.P.aux_decl_148)
  have q := fun l α => ((p l).2.1 α).imp fun _ u => And.intro (u.1.trans d) u.2
  refine ⟨⟨T 43 j, A.r, Q, hom, ind, mul, A.ne⟩, w, aux_decl_548 (aux_decl_728 (aux_decl_728 (aux_decl_548 le_rfl) (c 0)) (aux_decl_548 (c 1))), lw, Fin.forall_fin_two.2 ⟨q, fun l α => ?_⟩,
    aux_sym_10991, fun a m ν => let ⟨_, d, e⟩ := b a; aux_sym_7737 R n n' hN hN' d e (f a m ν)⟩
  obtain ⟨s, l', e⟩ := aux_sym_10991 l
  change ∃ p : MvPolynomial (Fin R.s) ℚ, _ ∧ (Q 1 l).coeff α = _
  rw [e, coeff_X_mul']
  split_ifs
  exacts [q _ _, ⟨0, Nat.zero_le _, (map_zero _).symm⟩]

end
end AuxNs3345.P
