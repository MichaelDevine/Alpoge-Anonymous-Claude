import Proofs.Derivation.DerivationMvpolyPoly63
import Proofs.Matrix.MatrixComplexEventually6
import Proofs.Derivation.DerivationMvpolyPolyIff4

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.C.AuxNs5729
open MvPolynomial hiding funext
open aux_sym_6671 aux_sym_6671.aux_sym_7961 Fintype
open aux_sym_7961.P (aux_injective_lem_259)
open aux_sym_4702 (aux_sym_6157 aux_sym_4014)
open M (aux_sym_6799 aux_sym_5458 aux_sym_67 aux_sym_7035 AuxStruct27)
open AuxNs924 (aux_sym_8505 aux_sym_2248 mvpoly_lem_295 aux_sym_10128 of_mvpoly_lem_49)
open scoped Classical
variable {T : aux_sym_6157} {m : T.aux_sym_6412} {R R' b e j n : ℕ} {F : ℕ → ℕ} {x : T.X} {Φ u : T.R} {f : T.F}

theorem aux_lem_585 {G : Subgroup T.G} {z : ℂ} (h : Val G x f z) (q : T.φ f * T.ι u = T.ι Φ) : z * T.ev x u = T.ev x Φ := by
  obtain ⟨_, p, -, g, -, -, -, aux_sym_6713, a, c⟩ := h
  refine mul_right_cancel₀ aux_sym_6713 ?_
  rw [mul_right_comm, c, ← map_mul, ← map_mul]
  exact congrArg _ (aux_injective_lem_259 (by rw [map_mul, map_mul, ← a, ← q, mul_right_comm]))
theorem aux_decl_187 (h : AuxStruct27 x) : ∃ ε, aux_sym_11009 x ε := by
  obtain ⟨L, ε, a, -⟩ := ring_hom_subring_iff_of_subgroup_lem_2 T ⊥ x
  have : ∀ f, f ∈ L := fun f => by
    obtain ⟨j, p, g, p1, g1, e⟩ := (T.aux_sym_1453 _).1 ⟨f, rfl⟩
    obtain rfl | aux_sym_6713 := eq_or_ne g 0
    · rw [(map_eq_zero T.φ).1 (e.trans (by simp))]; exact L.zero_mem
    have := (map_ne_zero_iff _ h).2 aux_sym_6713
    exact ((a f _).1 ⟨j, p, aux_mem_lem_478 p, g, aux_mem_lem_478 g, p1, g1, this, e ▸ div_mul_cancel₀ _ ((map_ne_zero_iff _ aux_injective_lem_259).2 aux_sym_6713),
      div_mul_cancel₀ _ this⟩).1
  exact ⟨ε.comp ((RingHom.id _).codRestrict L this), h, fun f => (a f _).2 ⟨this f, rfl⟩⟩
theorem aux_lem_8788 (h : aux_sym_67 m R) (l : R ≤ R') : aux_sym_67 m R' := ⟨le_trans h.1 l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l,
  h.2.2.2.2.1.trans l, fun w a w' a' q => h.2.2.2.2.2 w a w' a' fun P Q p r => q P Q (aux_sym_2248 p l) (aux_sym_2248 r l)⟩
theorem aux_lem_11723 (h : aux_sym_5458 m R Φ) (l : R ≤ R') : aux_sym_5458 m R' Φ := h.imp fun _ q => ⟨aux_sym_2248 q.1 l, q.2⟩
theorem aux_lem_28972 (h : aux_sym_67 m b) : AuxNs862 b fun j => aux_sym_5458 m (A j b) := of_card_lem_23 (c := algebraMap aux_sym_4014 T.R) (ρ := m.z) h.1 h.2.1
theorem aux_ne_zero_lem_380 (h : T.ev x u ≠ 0) : T.ι u ≠ 0 := (map_ne_zero_iff _ aux_injective_lem_259).2 fun z => h (by rw [z, map_zero])
theorem aux_lem_29097 {a : AuxStruct245 m n} (h : a.AuxStruct101 x) : aux_sym_6799 m x (a.I 0) ≠ 0 ∧ T.ev x (m.J a.I) ≠ 0 := mul_ne_zero_iff.1 ((map_mul _ _ _).symm.trans_ne h)
theorem aux_sym_3706 {i : m.κ} (z : T.ι (m.z i) ≠ 0) (h : aux_sym_5458 m (A j b) Φ) (d : T.aux_sym_235 e Φ) :
    ∃ y, T.φ y * T.ι (m.z i) ^ e = T.ι Φ ∧ aux_sym_3623 b (ringHomAlgHomDef_25 T) (ringHomDef_105 m i) j y := by
  obtain ⟨P, p, rfl⟩ := h
  obtain ⟨h1, h2⟩ := finset_eq_zero_of_sum_lem d (fun i => mvpoly_aeval_lem_62 m (homogeneousComponent_isHomogeneous i P))
    (show _ = ∑ i ∈ Finset.range (P.totalDegree + 1), _ by rw [← map_sum, sum_homogeneousComponent])
  have s : ∀ a, (homogeneousComponent e P).coeff a = 0 ∨ (homogeneousComponent e P).coeff a = P.coeff a := fun a => by
    rw [coeff_homogeneousComponent]; split_ifs <;> simp
  refine ⟨mvpolyRingHomEvalDef_2 m i (homogeneousComponent e P), ?_, _, ⟨(Finset.sup_mono fun a v => mem_support_iff.2 fun w => mem_support_iff.1 v
    ((s a).elim id (·.trans w))).trans p.1, fun a => (s a).elim (· ▸ AuxNs924.aux_sym_738 (AuxNs924.aux_lem_863 (p.2 a))) (· ▸ p.2 a)⟩, rfl⟩
  rw [mvpoly_aeval_eq_lem_83 m i z (homogeneousComponent_isHomogeneous e P), div_mul_cancel₀ _ (pow_ne_zero _ z)]
  by_cases l : e ∈ Finset.range (P.totalDegree + 1)
  · rw [h1 e l, if_pos rfl]
  · rw [h2 l, homogeneousComponent_eq_zero _ _ (by simpa using l), map_zero]
theorem aux_eq_lem_481 (c : m.κ →₀ ℕ) : m.aux_sym_176 c = aeval m.z (monomial c (1 : aux_sym_4014)) := by rw [aeval_monomial, map_one, one_mul]; rfl
theorem aux_lem_1128 (h : aux_sym_67 m b) {c} (k : c ∈ m.χ) : AuxNs30 b (monomial c (1 : aux_sym_4014)) :=
  ⟨(isHomogeneous_monomial _ (m.aux_sym_9719.2 c k)).totalDegree_le.trans h.2.2.1, AuxNs924.coeff_lem_53 ((aux_lem_2286 h.1).aux_sym_2814 (j := 0) (.inr (.inl rfl))) _⟩
theorem aux_lem_30051 (a : AuxStruct245 m n) (h : a.AuxStruct101 x) : T.aux_sym_235 (T.k * (T.n + 1) + 1) (m.J a.I) := by
  obtain ⟨I, rfl, t, d, ht⟩ := a
  exact aux_lem_32115 m I t (fun b => (ht b).1) fun z => h (by rw [z, mul_zero, map_zero])
theorem aux_decl_359 (g : AuxStruct114 F) (aux_sym_9531 : M.auxDef_4192 F) (aux_sym_5239 : auxDef_2796 F) (aux_sym_6188 : M.complexDef_352 F) (s : aux_sym_7035 m R) (a : AuxStruct245 m n) (h : a.AuxStruct101 x) (i l) : ∃ r,
    T.aux_sym_235 (T.k * (T.n + 1) + 1) r ∧ aux_sym_5458 m (F^[8] R) r ∧ T.φ (a.d i (ringHomDef_105 m (a.I 0) l)) * T.ι (m.J a.I) = T.ι r := by
  obtain ⟨r, r1, r2, aux_sym_1252⟩ : ∃ r ∈ T.aux_sym_35 m.Γ, T.aux_sym_235 (T.k * (T.n + 1) + 1) r ∧ T.φ (a.d i (ringHomDef_105 m (a.I 0) l)) * T.ι (m.J a.I) = T.ι r := by
    obtain ⟨I, rfl, t, d, ht⟩ := a
    exact eq_of_derivation_lem_256 m I t d (fun b => (ht b).1) (fun i b => (ht b).2 i) x h i l
  obtain ⟨ξ, ge⟩ := (aux_sym_9531 T m R s.1).2.1
  obtain ⟨ε, p⟩ := aux_decl_187 ge
  have s' := fun j : ℕ => aux_lem_8788 s.1 (J.aux_lem_28344 g j.zero_le R)
  have st := fun j => (Function.iterate_succ_apply' F j R).ge
  have v : a.AuxStruct101 ξ := (map_ne_zero_iff _ ge).2 fun z => h (by rw [z, map_zero])
  have v0 := (aux_lem_29097 v).1
  have o := le_trans (by decide : 1 ≤ 65536) s.1.1
  have t : K.R.aux_sym_8586 R (aux_sym_6799 m ξ) (ε (ringHomDef_105 m (a.I 0) l)) :=
    ⟨Polynomial.C (X (a.I 0)) * Polynomial.X + Polynomial.C (-X l), Polynomial.natDegree_linear_le.trans o,
      fun k => by
        rcases k with _ | _ | k
        · simpa using show AuxNs30 R (-X l : MvPolynomial m.κ aux_sym_4014) from ⟨by simpa using o, fun a => by
            rw [coeff_neg, coeff_X]; exact (aux_lem_2286 s.1.1).aux_sym_2814 (j := 0) (by split_ifs <;> simp)⟩
        · simpa using aux_sym_10128 o (a.I 0)
        · simpa [Polynomial.coeff_X] using mvpoly_lem_295 (σ := m.κ) (AuxNs924.aux_sym_738 (K := aux_sym_4014) o), by
        rw [Polynomial.eval₂_add, Polynomial.eval₂_mul_X, Polynomial.eval₂_C, Polynomial.eval₂_C, map_neg, add_neg_eq_zero, mul_comm]
        simpa only [RingHom.coe_coe, aeval_X, aux_sym_6799] using aux_lem_585 (p.2 _) ((congrArg (· * _) (aux_eq_lem_1833 m (a.I 0) l)).trans
          (div_mul_cancel₀ _ (aux_ne_zero_lem_380 v0))), fun z => v0 (by simpa using congrArg (·.coeff 1) z)⟩
  obtain ⟨q, aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620⟩ : K.R.aux_sym_8586 (F^[3] R) (aux_sym_6799 m ξ) (ε (a.d i (ringHomDef_105 m (a.I 0) l))) := K.R.complex_lem_306 (K.R.complex_lem_224
    (aux_sym_5239 T m _ (s' 2) ξ ε p n a i _ v (K.R.complex_lem_224 (K.R.complex_lem_130 s.1.1 s.1.2.1 t) (aux_sym_3388.aux_le_lem_3118 (i := 0) g R))) (st 2)) ()
  obtain ⟨P, p1, p2⟩ := s.2 a.I
  have c := mvpoly_of_card_lem_2 (K := aux_sym_4014) (s' 3).1 (s' 3).2.1
  have w : aeval (aux_sym_6799 m ξ) P = T.ev ξ (m.J a.I) := by rw [p2, mvpoly_aeval_eq_lem_75]; rfl
  have B := s.1.1
  refine ⟨r, r2, aux_lem_11723 (((aux_sym_6188 T m _ (s' 7) r).2 ?_).2.2.1 _ ((AuxNs4961.ad B (AuxNs4961.aux_sym_255 B (AuxNs4961.aux_sym_151 s.1.2.2.2.2.1) (AuxNs4961.ad B (j := 0) s.1.2.2.2.1 o))
    (AuxNs4961.aux_sym_151 o)).trans (aux_sym_3388.aux_le_lem_3118 (i := 0) g R)) r2 r1) (st 7), aux_sym_1252⟩
  rw [Function.iterate_succ_apply']
  refine (aux_sym_6188 T m _ (s' 6) r).1 ξ ge (K.R.complex_lem_224 (K.R.complex_lem_130 (s' 4).1 (s' 4).2.1 ⟨q.scaleRoots P, (q.natDegree_scaleRoots P).trans_le
    (aux_sym_1323.trans (J.aux_lem_28344 g (by decide) R)), fun k => ?_, ?_, fun z => aux_sym_9620 (Polynomial.ext fun k => ?_)⟩) (aux_sym_3388.aux_le_lem_3118 g R))
  · exact aux_sym_2248 (q.coeff_scaleRoots P k ▸ c.mul (c.le (i := 0) (aux_sym_1492 k)) (c.pow (j := 0) (aux_sym_2248 p1 (J.aux_lem_28344 g (a := 0) (by decide) R))
      ((Nat.sub_le _ _).trans aux_sym_1323))) (aux_sym_3388.aux_le_lem_3118 g R)
  · rw [← aux_lem_585 (p.2 _) aux_sym_1252, mul_comm, ← w]
    exact Polynomial.scaleRoots_eval₂_eq_zero _ aux_sym_4257
  · simpa [w, (aux_lem_29097 v).2] using congrArg (·.coeff k) z
section
variable {B σ : Type} [CommRing B] [Fintype σ] {q : Fin 2 → aux_sym_4014}
theorem conv (g : aux_sym_6058 R') (n : card (Fin 2 ⊕ σ) ≤ R') (l : A j b ≤ R') (h : ∀ z, aux_sym_1701 (A j b) z → aux_sym_10005 R' q z) {c : aux_sym_4014 →+* B} {ρ : σ → B}
    {y : B} (p : aux_sym_3623 b c ρ j y) : aux_sym_10005 (A 4 R') (Sum.elim (c ∘ q) ρ) y := by
  obtain ⟨P, p, rfl⟩ := p
  obtain ⟨Q, u, v⟩ := (of_card_lem_23 (c := algebraMap ℤ B) (ρ := Sum.elim (c ∘ q) ρ) g n).ev (j := 0) (f := c) (g := ρ)
    ((Fintype.card_le_of_injective _ Sum.inr_injective).trans n) (p.1.trans l) (fun a =>
      let ⟨Q, u, v⟩ := h _ (p.2 a)
      (congrArg (aux_sym_3623 R' · (Sum.elim (c ∘ q) ρ) 0 _) (RingHom.ext_int _ _)).mp (of_ring_hom_lem_232 (c := algebraMap ℤ aux_sym_4014) (ρ := q) c Sum.inl_injective
        (fun _ => rfl) ⟨Q, (aux_sym_8837.iff_of_mvpoly_lem_28 g).1 u, v⟩))
    fun t => aux_lem_29676 g (Sum.inr t)
  exact ⟨Q, (aux_sym_8837.iff_of_mvpoly_lem_28 (AuxNs4961.aux_sym_7269 g)).2 u, v⟩
omit [Fintype σ] in
theorem aux_lem_32800 {ρ : σ → B} {y : B} {S : Subring B} (s : ∀ i, ρ i ∈ S) (h : aux_sym_10005 R ρ y) : ∃ v : y ∈ S, aux_sym_10005 R (fun i => (⟨ρ i, s i⟩ : S)) ⟨y, v⟩ := by
  obtain ⟨P, p, rfl⟩ := h
  have e : aeval ρ P = (aeval (fun i => (⟨ρ i, s i⟩ : S)) P).1 := (comp_aeval_apply (f := fun i => (⟨ρ i, s i⟩ : S)) S.subtype.toIntAlgHom P).symm
  exact ⟨(congrArg (· ∈ S) e).mpr (Subtype.prop _), P, p, Subtype.ext e⟩
end
theorem aux_sym_874 (pt : auxDef_2992) (s : aux_sym_67 m b) (a : AuxStruct8 m n) (a0 : T.ev x a.u ≠ 0) (aux_sym_6786 : aux_sym_5458 m (A 7 b) a.u) (l : A 10 b ≤ R') {q : Fin 2 → aux_sym_4014}
    (k : card (Fin 2 ⊕ Option m.κ) ≤ b) (sq : ∀ i, aux_sym_1701 R' (q i)) {ρ : Fin 2 ⊕ Option m.κ → a.A}
    (r1 : ∀ i, T.φ (ρ (.inl i)) = T.ι (algebraMap aux_sym_4014 T.R (q i))) (r2 : ∀ i, T.φ (ρ (.inr (some i))) = T.ι (m.z i) / T.ι (m.z (a.I 0)))
    (aux_sym_1252 : T.φ (ρ (.inr none)) * T.ι a.u = T.ι (m.z (a.I 0) ^ a.e)) : aux_sym_7604 R' fun ξ : _ → ℂ => ∃ y : a.A →+* ℂ, ξ = y ∘ ρ := by
  rintro w _ w' ξ h ⟨y, rfl⟩
  obtain ⟨-, ex, al⟩ := (pt T m n).1 a
  obtain ⟨P, p, aux_sym_6786⟩ := aux_sym_6786
  have v : ∀ x ε, a.aux_sym_6738 x ε → aux_sym_6799 m x (a.I 0) ≠ 0 ∧ (∀ i, ε (ρ (.inl i)) = q i) ∧ (∀ i, ε (ρ (.inr (some i))) * aux_sym_6799 m x (a.I 0) = aux_sym_6799 m x i) ∧
      ε (ρ (.inr none)) * T.ev x a.u = aux_sym_6799 m x (a.I 0) ^ a.e := fun x ε t =>
    have z := (aux_lem_29097 (aux_sym_7961.P.aux_lem_25286 a t.1)).1
    ⟨z, fun i => by simpa using aux_lem_585 (u := 1) (t.2 _) ((congrArg _ T.ι.map_one).trans ((mul_one _).trans (r1 i))), fun i => aux_lem_585 (t.2 _)
      (by rw [r2, div_mul_cancel₀ _ (aux_ne_zero_lem_380 z)]), (aux_lem_585 (t.2 _) aux_sym_1252).trans (map_pow _ _ _)⟩
  have aux_sym_538 : ∀ x, T.ev x a.u = aeval (aux_sym_6799 m x) P := fun x => by rw [aux_sym_6786, mvpoly_aeval_eq_lem_75]; rfl
  obtain ⟨g, x₀, t⟩ := al (fun z => a0 (by rw [z, map_zero])) y
  obtain ⟨z, v1, v2, v3⟩ := v _ _ t
  have e0 : aux_sym_6799 m ((Units.mk0 _ z)⁻¹ • x₀) = g ∘ (y ∘ ρ) ∘ .inr ∘ some := funext fun i => (m.aux_sym_7014 i _ _).trans (by
    rw [pow_one, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_eq_iff_eq_mul₀ z, mul_comm]; exact (v2 i).symm)
  have aux_sym_7635 := Sum.inr_injective (α := Fin 2) |>.comp (Option.some_injective m.κ)
  obtain ⟨x₁, e1⟩ := s.2.2.2.2.2 _ _ _ _ (of_ring_hom_complex_lem_18 h g aux_sym_7635 ((AuxNs4961.aux_sym_151 le_rfl).trans l)) ⟨_, e0⟩
  have h' := of_ring_hom_complex_lem_18 h g Function.injective_id le_rfl
  have c := mvpoly_of_card_lem_2 (K := aux_sym_4014) s.1 k
  have o : 1 ≤ A 7 b := AuxNs4961.aux_sym_2745 s.1 (by decide)
  have u0 : aux_sym_6799 m x₁ (a.I 0) = 1 := (congrFun e1 _).trans (AuxNs924.eq_of_complex_lem_939 h' (aux_sym_8505 ((aux_lem_2286 s.1).aux_sym_2814 (.inr (.inl rfl))) l)
    (mul_right_cancel₀ z ((v2 _).trans (one_mul _).symm)))
  have u1 : g (ξ (.inr none)) * T.ev x₁ a.u = 1 := by
    have := aeval_eq_zero_of_mvpoly_complex_lem_9 h' (aux_sym_2248 (c.aux_sym_60 (c.mul (aux_sym_10128 o (.inr none)) (of_mvpoly_lem_49 aux_sym_7635 p)) (c.aux_sym_2814 (.inr (.inl rfl)))) l) (by
      rw [map_sub, map_mul, aeval_X, aeval_rename, map_one, sub_eq_zero]
      refine (congrArg _ ((congrArg (aeval · P) e0.symm).trans ((aux_sym_538 _).symm.trans (a.hu.1 _ _)))).trans ((mul_left_comm _ _ _).trans
        ((congrArg _ v3).trans ?_))
      rw [← mul_pow, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel₀ z, one_pow])
    rw [map_sub, map_mul, aeval_X, aeval_rename, map_one, sub_eq_zero] at this
    rwa [aux_sym_538, e1]
  obtain ⟨ε, t⟩ := ex x₁ (right_ne_zero_of_mul_eq_one u1)
  obtain ⟨-, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := v _ _ t
  refine ⟨g.symm.toRingHom.comp ε, funext fun i => g.eq_symm_apply.2 ?_⟩
  rcases i with i | _ | i
  · exact (AuxNs924.eq_of_complex_lem_939 h' (K.AuxNs6209.aux_sym_2284 (algebraMap aux_sym_4014 ℂ) (sq i)) (v1 i)).trans (aux_sym_3055 i).symm
  · exact mul_right_cancel₀ t.1 (u1.trans (aux_sym_9490.trans (by rw [u0, one_pow])).symm)
  · exact (congrFun e1 i).symm.trans ((aux_sym_2416 i).symm.trans (by rw [u0, mul_one]))
theorem ring (pt : auxDef_2992) (s : aux_sym_7035 m b) (a : AuxStruct245 m n) (h : a.AuxStruct101 x) {c} (k : c ∈ m.χ) (aux_sym_4128 : T.ev x (m.aux_sym_176 c) ≠ 0) (aux_sym_1377 : T.ev x u ≠ 0) {E : ℕ}
    (aux_sym_1904 : T.aux_sym_235 (E * (T.k * (T.n + 1) + 2)) u) (aux_sym_10280 : E ≤ A 1 b) (aux_sym_6786 : aux_sym_5458 m (A 6 b) u) (l : A 30 b ≤ R') {q : Fin 2 → aux_sym_4014}
    (cd : card (Fin 2 ⊕ Option m.κ) ≤ b) (sq : ∀ i, aux_sym_1701 R' (q i)) (aux_sym_3836 : ∀ z, aux_sym_1701 (A 30 b) z → aux_sym_10005 R' q z)
    (du : ∀ i l, ∃ r, T.aux_sym_235 (T.k * (T.n + 1) + 1) r ∧ aux_sym_5458 m b r ∧ T.φ (a.d i (ringHomDef_105 m (a.I 0) l)) * T.ι (m.J a.I) = T.ι r) :
    ∃ (a' : AuxStruct8 m n) (ρ : Fin 2 ⊕ Option m.κ → a'.A) (υ : Option m.κ → T.F), a'.toAuxStruct245 = a ∧ T.ev x a'.u ≠ 0 ∧ aux_sym_5458 m (A 7 b) a'.u ∧
      ↑a'.cs = Set.range q ∧ aux_sym_5771 (A 4 R') ρ ∧ (∀ i, T.φ (ρ (.inl i)) = T.ι (algebraMap aux_sym_4014 T.R (q i))) ∧
      (∀ i, T.φ (ρ (.inr (some i))) = T.ι (m.z i) / T.ι (m.z (a.I 0))) ∧ ∀ S, S = aux_sym_3623 b (ringHomAlgHomDef_25 T) υ →
      (∀ f, S 30 f → ∃ v : f ∈ a'.A, aux_sym_10005 (A 4 R') ρ ⟨f, v⟩) ∧ (∀ i, S 0 (a.t i) ∧ (∀ t, S 12 (a.d i (ρ t))) ∧ ∀ j f, 12 ≤ j → S j f → S (j + 3) (a.d i f)) ∧
      (∀ f, aux_sym_9773 b m a (aux_sym_5458 m b) f → S 9 f) ∧ ∀ f, T.φ f * T.ι u = T.ι (m.z (a.I 0) * m.J a.I) ^ E → S 3 f := by
  have B := s.1.1
  have B' : aux_sym_6058 R' := (AuxNs4961.aux_sym_7269 B).trans l
  have z0 : T.ι (m.z (a.I 0)) ≠ 0 := aux_ne_zero_lem_380 (aux_lem_29097 h).1
  have r := aux_lem_28972 s.1
  have aux_sym_5355 : T.aux_sym_235 m.e (m.aux_sym_176 c) := aux_eq_lem_481 c ▸ mvpoly_aeval_lem_62 m (isHomogeneous_monomial _ (m.aux_sym_9719.2 c k))
  have aux_sym_10448 : aux_sym_5458 m (A 0 b) (m.aux_sym_176 c) := ⟨_, aux_lem_1128 s.1 k, aux_eq_lem_481 c⟩
  have sU : aux_sym_5458 m (A 7 b) (m.z (a.I 0) * m.J a.I * m.aux_sym_176 c * u) :=
    r.mul (r.le (r.mul (r.mul (j := 0) (aux_lem_29676 (c := algebraMap aux_sym_4014 T.R) B (a.I 0)) (s.2 a.I)) (r.le aux_sym_10448))) aux_sym_6786
  have aux_sym_7338 : T.ev x (m.z (a.I 0) * m.J a.I * m.aux_sym_176 c * u) ≠ 0 := by rw [map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero h aux_sym_4128) aux_sym_1377
  obtain ⟨J, aux_sym_6704, aux_sym_2033⟩ := aux_sym_3706 (j := 0) z0 (s.2 a.I) (aux_lem_30051 a h)
  obtain ⟨y, aux_sym_2778, y2⟩ := aux_sym_3706 z0 aux_sym_10448 aux_sym_5355
  obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := aux_sym_3706 z0 aux_sym_6786 aux_sym_1904
  have aux_sym_4540 : T.φ (J * y * w) * T.ι (m.z (a.I 0)) ^ (1 + (T.k * (T.n + 1) + 1) + m.e + E * (T.k * (T.n + 1) + 2)) =
      T.ι (m.z (a.I 0) * m.J a.I * m.aux_sym_176 c * u) := by simp only [map_mul, ← aux_sym_6704, ← aux_sym_2778, ← aux_sym_3055]; ring
  have aux_sym_9513 : J * y * w ≠ 0 := fun z => aux_ne_zero_lem_380 aux_sym_7338 (by rw [← aux_sym_4540, z, map_zero, zero_mul])
  obtain ⟨v, aux_sym_8256⟩ : ∃ v, v * (J * y * w) = 1 := ⟨_, inv_mul_cancel₀ aux_sym_9513⟩
  have aux_sym_3476 : T.φ v * T.ι (m.z (a.I 0) * m.J a.I * m.aux_sym_176 c * u) =
      T.ι (m.z (a.I 0) ^ (1 + (T.k * (T.n + 1) + 1) + m.e + E * (T.k * (T.n + 1) + 2))) := by
    rw [← aux_sym_4540, ← mul_assoc, ← map_mul, aux_sym_8256, map_one, one_mul, map_pow]
  let υ : Option m.κ → T.F := fun t => t.elim v (ringHomDef_105 m (a.I 0))
  have n1 := (Fintype.card_le_of_injective _ Sum.inr_injective).trans cd
  have g := of_card_lem_23 (c := ringHomAlgHomDef_25 T) (ρ := υ) B n1
  have aux_sym_6713 := of_card_lem_23 (c := ringHomAlgHomDef_25 T) (ρ := ringHomDef_105 m (a.I 0)) B s.1.2.1
  have up : ∀ j f, aux_sym_3623 b (ringHomAlgHomDef_25 T) (ringHomDef_105 m (a.I 0)) j f → aux_sym_3623 b (ringHomAlgHomDef_25 T) υ j f := fun j f =>
    of_ring_hom_lem_232 (.id _) (Option.some_injective _) fun _ => rfl
  have aux_sym_8367 : aux_sym_3623 b (ringHomAlgHomDef_25 T) υ 0 v := aux_lem_29676 B none
  have h_step_56065 := g.mul (g.le (g.mul aux_sym_8367 (up _ _ y2))) (up _ _ aux_sym_2416)
  have aux_sym_7136 : ∀ {f y' : T.F} {e}, T.φ f * T.φ J ^ e = T.φ y' → f = y' * (v * y * w) ^ e := fun {f y' e} t => by
    rw [← T.φ.injective ((map_mul _ _ _).trans ((congrArg _ (map_pow _ _ _)).trans t)), mul_assoc, ← mul_pow,
      show J * (v * y * w) = 1 by rw [← aux_sym_8256]; ring, one_pow, mul_one]
  have aux_sym_7769 := fun i => eq_zero_of_derivation_ring_hom_lem_6 (ringHomAlgHomDef_25 T) (a.d i)
  have d1 : ∀ i t, aux_sym_3623 b (ringHomAlgHomDef_25 T) υ 8 (a.d i (ringHomDef_105 m (a.I 0) t)) := fun i t => by
    obtain ⟨p, p1, p2, aux_sym_838⟩ := du i t
    obtain ⟨y', aux_sym_2364, aux_sym_7726⟩ := aux_sym_3706 (j := 0) z0 p2 p1
    rw [aux_sym_7136 (f := a.d i (ringHomDef_105 m (a.I 0) t)) (y' := y') (e := 1) (mul_right_cancel₀ (pow_ne_zero _ z0) (by rw [pow_one, mul_assoc, aux_sym_6704, aux_sym_838, aux_sym_2364])), pow_one]
    exact g.mul (g.le (up _ _ aux_sym_7726)) h_step_56065
  have d2 : ∀ i t, aux_sym_3623 b (ringHomAlgHomDef_25 T) υ 12 (a.d i (υ t)) := by
    rintro i (_ | t)
    · rw [show a.d i (υ none) = -1 * (v * v) * a.d i (J * y * w) from (a.d i).leibniz_of_mul_eq_one aux_sym_8256 |>.trans (by
        rw [smul_eq_mul]; ring)]
      exact g.mul (g.le (g.mul (g.aux_sym_2814 (.inr (.inr rfl))) (g.mul aux_sym_8367 aux_sym_8367))) (of_derivation_card_lem_3 B s.1.2.1 g up _ (aux_sym_7769 i) (d1 i)
        (aux_sym_6713.le (aux_sym_6713.mul (aux_sym_6713.le (aux_sym_6713.mul aux_sym_2033 y2)) aux_sym_2416)))
    · exact g.le (d1 i t)
  have d3 : ∀ i t, aux_sym_3623 b (ringHomAlgHomDef_25 T) υ 12 (a.d i (Sum.elim (ringHomAlgHomDef_25 T ∘ q) υ t)) := fun i => Sum.rec (fun t => g.aux_sym_2814 (.inl (aux_sym_7769 i _))) (d2 i)
  have h_step_32550 := cd.trans ((AuxNs4961.aux_sym_151 le_rfl).trans l)
  have el := fun f (p : aux_sym_3623 b (ringHomAlgHomDef_25 T) υ 30 f) => aux_lem_32800 (fun i => Subring.subset_closure (Set.mem_range_self i)) (conv B' h_step_32550 l aux_sym_3836 p)
  have cs : ((Finset.univ.image q : Finset aux_sym_4014) : Set aux_sym_4014) = Set.range q := by simp
  have cl : ∀ p, aux_sym_5458 m (A 30 b) p → p ∈ Subring.closure (algebraMap aux_sym_4014 T.R '' (Finset.univ.image q : Finset aux_sym_4014) ∪ Set.range m.z) := fun p t =>
    (aux_lem_32800 (Sum.rec (fun i => Subring.subset_closure (.inl ⟨_, cs.ge ⟨i, rfl⟩, rfl⟩)) fun i => Subring.subset_closure (.inr ⟨i, rfl⟩))
      (conv (c := algebraMap aux_sym_4014 T.R) (ρ := m.z) B' (le_trans (by simp) h_step_32550) l aux_sym_3836 t)).1
  let a' : AuxStruct8 m n := ⟨a, _, _, Finset.univ.image q, .closure (Set.range (Sum.elim (ringHomAlgHomDef_25 T ∘ q) υ)),
    ⟨aux_lem_9841 (aux_lem_9841 (aux_lem_9841 (m.aux_sym_7014 _) (aux_lem_30051 a h)) aux_sym_5355) aux_sym_1904, c, k, u, rfl, Set.pair_subset (cl _ (r.le aux_sym_6786))
      (cl _ (r.le (i := 0) (s.2 _)))⟩, by
      rw [RingHom.map_closure, cs, ← Set.range_comp, ← Set.range_comp, Sum.comp_elim, Set.Sum.elim_range, Option.range_eq, Set.union_insert]
      exact congrArg _ (congrArg₂ _ ((eq_div_iff (aux_ne_zero_lem_380 aux_sym_7338)).2 (aux_sym_3476.trans (map_pow _ _ _))) (congrArg₂ _
        (congrArg _ (funext fun i => alg_hom_eq_lem_364 _)) (congrArg _ (funext (aux_eq_lem_1833 m _))))), fun i f p => by
      induction p using Subring.closure_induction with
      | mem f p => obtain ⟨t, rfl⟩ := p; exact (el _ (g.le (d3 i t))).1
      | zero => simp
      | one => simp
      | add f f' _ _ p p' => rw [map_add]; exact add_mem p p'
      | neg f _ p => rw [map_neg]; exact neg_mem p
      | mul f f' t t' p p' => rw [Derivation.leibniz]; exact add_mem (mul_mem t p') (mul_mem t' p)⟩
  refine ⟨a', fun i => ⟨_, Subring.subset_closure ⟨i, rfl⟩⟩, υ, rfl, aux_sym_7338, sU, cs, ⟨AuxNs4961.aux_sym_151 h_step_32550, eq_top_iff.2 fun f _ =>
    (Subring.mem_map.1 (?_ : f.1 ∈ Subring.map a'.A.subtype _)).elim fun z t => (congrArg (· ∈ _) (Subtype.ext t.2)).mp t.1,
    aux_sym_874 pt s.1 a' aux_sym_7338 sU (AuxNs4961.aux_sym_151 ((AuxNs4961.aux_le_lem_8047 (by decide)).trans l)) cd (fun i => aux_sym_8505 (sq i) (AuxNs4961.aux_sym_151 le_rfl))
      (fun _ => alg_hom_eq_lem_364 _) (aux_eq_lem_1833 m _) aux_sym_3476⟩, fun _ => alg_hom_eq_lem_364 _, aux_eq_lem_1833 m _, ?_⟩
  · rw [RingHom.map_closure, ← Set.range_comp]; exact f.2
  rintro _ rfl
  refine ⟨el, fun i => ⟨T.φ.injective ((a.ht i).1.trans (aux_eq_lem_1833 m _ _).symm) ▸ aux_lem_29676 B (some _), d3 i, fun j f t =>
    of_derivation_card_lem_3 B n1 g (fun _ _ => id) _ (aux_sym_7769 i) fun p => g.le (d2 i p)⟩, fun f ⟨e, e1, p, _, p2, p1, aux_sym_838⟩ => ?_, fun f t => ?_⟩
  · obtain ⟨y', aux_sym_2364, aux_sym_7726⟩ := aux_sym_3706 (j := 0) z0 p2 p1
    rw [aux_sym_7136 (f := f) (y' := y') (e := e) (mul_right_cancel₀ (pow_ne_zero _ z0) (Eq.trans (by rw [← aux_sym_838, map_mul, ← aux_sym_6704]; ring) aux_sym_2364.symm))]
    exact g.mul (g.le (up _ _ aux_sym_7726)) (g.pow h_step_56065 (AuxNs4961.aux_sym_151 e1))
  · have : f * w = J ^ E := T.φ.injective (mul_right_cancel₀ (pow_ne_zero (E * (T.k * (T.n + 1) + 2)) z0) (by
      rw [map_mul, mul_assoc, aux_sym_3055, t, map_mul, ← aux_sym_6704, map_pow]; ring))
    rw [show f = J ^ E * (v * J * y) by linear_combination -f * aux_sym_8256 + v * J * y * this]
    exact g.mul (g.pow (g.le (up _ _ aux_sym_2033)) aux_sym_10280) (g.mul (g.mul aux_sym_8367 (up _ _ aux_sym_2033)) (g.le (up _ _ y2)))

end aux_sym_4729.C.AuxNs5729
