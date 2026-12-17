import Proofs.Derivation.DerivationKaehlerMvpolyNeZero2
import Proofs.IntermediateField.IntermediateFieldPolyFinrankMem5

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.AuxNs64.P
open aux_sym_6671.aux_sym_4702 Matrix MvPowerSeries Finset
open aux_sym_6671.aux_sym_4702.aux_sym_6157 hiding X ext

variable {T : aux_sym_6157} {m : T.aux_sym_6412} {V : ValuationSubring ℂ} {p N N' : ℕ} {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ} {φ φ' : κ →+* κ}
  {x : T.X} {I : aux_sym_6119 m} {τ : T.R →ₐ[aux_sym_4014] AuxNs30 T ℂ}
theorem prod_of_ring_hom_list_lem (R : aux_sym_6687 r) (L : List (κ →+* κ)) (h : ∀ φ ∈ L, aux_sym_1905 r r φ p) : aux_sym_1905 r r L.prod (p ^ L.length) := by
  induction L with
  | nil => exact ⟨fun j => aux_lem_15369 (m.aux_sym_7014 j), iff_of_ring_hom_lem_4.2 Function.surjective_id, Set.image_id _⟩
  | cons φ L ih =>
    have a := h φ (.head _)
    have b := ih fun φ k => h φ (.tail _ k)
    rw [List.prod_cons, List.length_cons, pow_succ']
    exact ⟨fun j => of_ring_hom_lem_117 R a (b.1 j), aux_lem_22717 a.2.1 b.2.1, (Set.image_comp φ _ _).trans (by rw [b.2.2, a.2.2])⟩
theorem prod_mem_of_ring_hom_list_lem (L : List (κ →+* κ)) (h : ∀ a ∈ L, Commute a φ) (k : φ ∈ L) (y : κ) : L.prod y ∈ φ.range := by
  induction L with
  | nil => cases k
  | cons a L ih =>
    obtain rfl | k := List.mem_cons.1 k
    · exact ⟨_, rfl⟩
    obtain ⟨t, e⟩ := ih (fun b q => h b (.tail _ q)) k
    exact ⟨a t, (RingHom.congr_fun (h a (.head _)) t).symm.trans (congrArg a e)⟩
theorem of_alg_hom_lem_55 {s s' g g'} {Φ Φ' : T.R ≃ₐ[aux_sym_4014] T.R} (b : aux_sym_5800 s g Φ) (b' : aux_sym_5800 s' g' Φ') : aux_sym_5800 (s' * s) (g' * g) (Φ'.trans Φ) :=
  fun x f => by rw [AlgEquiv.trans_apply, b, b', T.aux_sym_1126, mul_smul, mul_smul]

theorem aux_sym_240 (aux_sym_9412 : auxDef_3965) (G : AuxStruct77 m V p) (R : aux_sym_6687 r) (k : auxDef_1495 m V x I τ) : ∃ (L : Type) (_ : Field L) (η : AuxNs30 T V →+* L) (e : κ →+* L),
    (∀ F, η F = 0 → V.valuation (constantCoeff F).1 < 1) ∧ (∀ Φ φ, aux_sym_5586 Φ r r φ τ → ∃ σ : m.A V ⊤ →+* AuxNs30 T V,
      ∀ a, MvPowerSeries.map V.subtype (σ a) = τ (Φ a.1) ∧ e (φ (r a)) = η (σ a)) ∧ aux_sym_5586 .refl r r 1 τ ∧
    ∀ c D, V.valuation (T.ev x (aux_sym_260 m c I)) = 1 → aux_sym_10287 p r c I D → ∀ y F i, e y = η F → e (D i y) = η (pderiv i F) := by
  have i := (aux_sym_9412 T m V p G x).2 I τ k
  obtain ⟨L, _, η, h1, h2⟩ := aux_sym_36 (Fin (T.n + 1)) V
  obtain ⟨σ, s⟩ := lift ((τ : T.R →+* AuxNs30 T ℂ).comp (m.A V ⊤).subtype) fun a => (i a).1
  obtain ⟨e, he⟩ := aux_sym_4696 R (η.comp σ) fun a => (h1 _).trans (s a ▸ (i a).2)
  replace he : ∀ a, e (r a) = η (σ a) := he
  refine ⟨L, _, η, e, fun F z => (h1 F).1 z 0, fun Φ φ c => (lift (((τ : T.R →+* AuxNs30 T ℂ).comp (Φ : T.R →+* T.R)).comp
    (m.A V ⊤).subtype) fun a => (c a).1).imp fun σ' s' a => ⟨s' a, ?_⟩, fun a => ⟨(i a).1, fun b b' q => (i (a * b' - b)).2.2
      ((R.1 _).1 (by rw [map_sub, map_mul, ← q]; exact sub_self _))⟩, fun c D u d y F j q => ?_⟩
  · obtain ⟨b, b', z, q⟩ := aux_sym_4111 R (φ (r a))
    refine mul_right_cancel₀ ((map_ne_zero e).2 z) ?_
    rw [← map_mul, q, he, he, ← map_mul, eq_comm, ← sub_eq_zero, ← map_sub, h1, map_sub, map_mul, s, s, s']
    simpa using (c a).2 b b' q
  have aux_sym_572 : ∀ a, e (D j (r a)) = η (pderiv j (σ a)) := fun a => by
    obtain ⟨N, b, q, q'⟩ := d.reg j a ⟨_, aux_mem_lem_1971 G c I⟩ rfl
    refine mul_left_cancel₀ (pow_ne_zero N ((map_ne_zero e).2 fun z => (aux_lt_lem_957 k.1.1 ((R.1 ⟨_, aux_mem_lem_1971 G c I⟩).1 z)).ne u)) ?_
    rw [← map_pow, ← map_mul, q, map_pow, he, he, ← map_pow, ← map_mul]
    exact congrArg η (injective_of_complex_lem_4 V (by rw [map_mul, map_pow, ← eq_of_ring_hom_lem_22, s, s, s, ← aux_eq_lem_3546]; exact (q' x τ (aux_sym_8036 u).1 k.2.2).symm))
  obtain ⟨a, b, z, t⟩ := aux_sym_4111 R y
  have := h2 j (F * σ b - σ a) (by rw [map_sub, map_mul, ← q, ← he, ← he, ← map_mul, t, sub_self])
  simp only [map_sub, map_add, map_mul, Derivation.leibniz, smul_eq_mul, ← aux_sym_572, ← he, ← q, ← t] at this
  exact mul_left_cancel₀ ((map_ne_zero e).2 z) (by linear_combination -this)

theorem aux_lem_12001 (aux_sym_9412 : auxDef_3965) (cm : auxDef_10406) (aux_sym_3555 : auxDef_7453) : listProdDef := by
  rintro T m - V p κ - _ - r - G - R - can x s δ Φ φ ⟨pf, ⟨pt, fx⟩, v, l, ⟨v1, v2⟩, tg⟩
  obtain ⟨I, τ, k⟩ := (aux_sym_9412 T m V p G x).1 pt
  obtain ⟨L, _, η, e, h1, h2, h3, h4⟩ := aux_sym_240 aux_sym_9412 G R k
  have c : ∀ j, aux_sym_5586 (Φ j) r r (φ j) τ := fun j => (pf j).reg 1 (one_mem _) 1 (one_mem _) _ x I τ (by simpa using (pf j).pb) k
    (by simpa [fx] using pt)
  have co : ∀ i j, Commute (φ i) (φ j) := fun i j => RingHom.ext fun y => by
    have a := fun i j => h2 _ _ (cm T m m V p κ κ r r G G R R m κ r _ _ _ _ x I τ _ _ I τ (pf i).pb k (c i) ((fx i).1.symm ▸ k) (c j))
    obtain ⟨⟨σ, a1⟩, σ', a2⟩ := a i j, a j i
    have : ∀ a, φ i (φ j (r a)) = φ j (φ i (r a)) := fun a => e.injective ((a1 a).2.trans (.trans (congrArg η (injective_of_complex_lem_4 V (by
      rw [(a1 a).1, (a2 a).1]
      exact congrArg τ (aux_eq_lem_11073 fun x => by
        rw [of_alg_hom_lem_55 (pf i).pb (pf j).pb, of_alg_hom_lem_55 (pf j).pb (pf i).pb, mul_comm, ((fx j).2 i).eq])))) (a2 a).2.symm))
    obtain ⟨a, b, rfl⟩ := R.2 y
    simp only [RingHom.mul_def, RingHom.comp_apply, map_div₀, this]
  have aux_sym_7426 := prod_of_ring_hom_list_lem R (.ofFn φ) (List.forall_mem_ofFn_iff.2 fun j => (pf j).aux_sym_7426)
  rw [List.length_ofFn] at aux_sym_7426
  refine ⟨co, aux_sym_7426, fun j₁ j₂ => ?_⟩
  have d0 : aux_sym_9604 r 0 _ := of_ring_hom_lem_117 R aux_sym_7426 (aux_lem_31822 (aux_lem_15369 (a := aux_sym_5491 m V j₁) (m.aux_sym_7014 _)) (aux_lem_15369 (a := aux_sym_5491 m V j₂) (m.aux_sym_7014 _)))
  have aux_sym_5923 := fun j => prod_mem_of_ring_hom_list_lem (.ofFn φ) (List.forall_mem_ofFn_iff.2 fun i => co i j) (List.mem_ofFn.2 ⟨j, rfl⟩)
    (r (aux_sym_5491 m V j₁) / r (aux_sym_5491 m V j₂))
  generalize (List.ofFn φ).prod _ = y at d0 aux_sym_5923
  obtain ⟨-, ⟨c₀, hc, u⟩, t⟩ := k
  obtain ⟨D, d⟩ := aux_sym_3555 T m m V p κ κ r r G G R R can c₀ hc I ⟨_, aux_mem_lem_1971 G c₀ I⟩ rfl fun z => (aux_lt_lem_957 pt.1 ((R.1 _).1 z)).ne u
  have := aux_sym_1734 G R
  have := Fact.mk G.1
  choose σ s1 using fun j => h2 _ _ (c j)
  obtain ⟨σ₀, s0⟩ := h2 _ _ h3
  have mp : ∀ {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (M : Fin T.n → aux_sym_5046 (T.n + 1) A) (w : Fin (T.n + 1) → A),
      f (∑ j, adjugate (M j) + vecMulVec (Pi.single 0 1) w).det = (∑ j, adjugate (of fun i b => f (M j i b)) +
        vecMulVec (Pi.single 0 1) fun i => f (w i)).det := fun f M w => by
    rw [f.map_det, map_add, map_sum]
    exact congrArg det (congrArg₂ _ (sum_congr rfl fun j _ => f.map_adjugate _) (Matrix.ext fun i b => by
      simp [vecMulVec_apply, Pi.single_apply, apply_ite f]))
  refine (d.ker y).1 (congrFun (eq_zero_of_mulVec_eq_zero (M := ∑ j, adjugate (of fun i b => D i (φ j (r (aux_sym_5491 m V (I b))))) +
    vecMulVec (Pi.single 0 1) fun i => r (aux_sym_5491 m V (I i))) (fun z => ?_) ?_))
  · have aux_sym_3129 := (aux_lem_3202 (pt.1 _) (m.aux_mem_lem_930 pt.1 _ (aux_mem_lem_31 G I)) (aux_lem_3202 (m.aux_mem_lem_930 pt.1 _ (m.aux_mem_lem_1651 V (K := ⊤) c₀))
      (mul_mem (pt.1 (I 0)) (m.aux_mem_lem_930 pt.1 _ (aux_mem_lem_31 G I))) (by rwa [← map_mul, ← map_mul])).2).1
    have aux_sym_10892 : ∀ i f, v i f = ∑ b, v i (m.z (I b)) * constantCoeff (pderiv b (τ f)) := fun i => mvpoly_sum_eq_of_alg_hom_lem G hc (aux_sym_8036 u).1 t (v i).toAddMonoidHom (v1 i) fun a => by
      rw [Algebra.algebraMap_eq_smul_one]
      exact (map_smul (v i) a 1).trans (smul_eq_zero_of_right _ (by simpa using v1 i 1 1))
    have aux_sym_538 := fun f => aux_decl_153 G hc (aux_sym_8036 u).1 t (f := f)
    refine (h1 (∑ j, adjugate (of fun i b => pderiv i (σ j (aux_sym_5491 m V (I b)))) + vecMulVec (Pi.single 0 1) fun i => σ₀ (aux_sym_5491 m V (I i))).det
      (by rw [← map_zero e, ← z, mp, mp]; simp only [of_apply, h4 _ _ u d _ _ _ (s1 _ _).2, ← (s0 _).2]; rfl)).ne
      ((congrArg _ (mp (V.subtype.comp constantCoeff) _ _)).trans ?_)
    simp only [RingHom.comp_apply, ← constantCoeff_map, of_apply, ← eq_of_ring_hom_lem_22, (s1 _ _).1, (s0 _).1, t.1]
    refine aux_decl_68 (P := of (Fin.cons (fun b => T.ev x (m.z (I b))) fun i b => v i (m.z (I b)))) (l := fun j => Fin.cons 1 (l j))
      (fun z => ?_) aux_sym_3129 (fun j => Matrix.ext fun i b => ?_) (fun j i => i.cases (fun _ => map_one _) fun i n =>
        (tg j i).2.trans (if_neg fun q => n (congrArg _ q))) fun j => ((tg j j).2.trans (if_pos rfl)).trans_lt (aux_sym_10943 G)
    · obtain ⟨w, aux_sym_6643, q⟩ := exists_vecMul_eq_zero_iff.2 z
      replace q : ∀ b, w 0 * T.ev x (m.z (I b)) + ∑ i : Fin T.n, w i.succ * v i (m.z (I b)) = 0 := fun b =>
        (Fin.sum_univ_succ _).symm.trans (congrFun q b)
      have := congrFun (v2 (w 0) (fun i => w i.succ) fun j => by
        rw [aux_sym_538 _ (m.aux_sym_7014 j), sum_congr rfl fun i _ => congrArg (w i.succ * ·) (aux_sym_10892 i _)]
        simp only [Finset.mul_sum, ← mul_assoc]
        rw [sum_comm, ← sum_add_distrib]
        exact sum_eq_zero fun b _ => by rw [← sum_mul, ← add_mul]; exact mul_eq_zero_of_left (q b) _)
      exact aux_sym_6643 (funext (Fin.cases (by simpa [this, (aux_iff_lem_1376.1 aux_sym_3129).1] using q 0) this))
    rw [diagonal_mul, mul_apply]
    refine i.cases ((aux_sym_538 _ fun t x => ?_).symm.trans (((pf j).pb x _).trans (by rw [(fx j).1]; exact (one_mul _).symm)))
      fun i => (aux_sym_10892 i _).symm.trans ((tg j i).1 _)
    simp only [(pf j).pb _, T.aux_sym_1126, smul_comm (s j) t]
    exact m.aux_sym_7014 _ t _
  rw [add_mulVec, sum_mulVec, vecMulVec_mulVec, dotProduct, d.aux_sym_7523 0 y d0, sum_eq_zero fun j _ => ?_]
  · simp
  obtain ⟨w, rfl⟩ := aux_sym_5923 j
  obtain ⟨θ, aux_sym_517⟩ := aux_sym_4005 (pf j).aux_sym_7426.2.1 (pf j).ins.1 (pf j).ins.2
  have sp := d.span κ (.id κ) θ.toLinearMap.toAddMonoidHom θ.leibniz
  rw [show (fun i => D i (φ j w)) = (of fun i b => D i (φ j (r (aux_sym_5491 m V (I b))))) *ᵥ fun b => φ j (D b w) from funext fun i =>
    d.span κ (φ j) ((D i).toLinearMap.toAddMonoidHom.comp (φ j).toAddMonoidHom) (fun a b => (congrArg (D i) (map_mul (φ j) a b)).trans
      ((D i).leibniz _ _)) w, mulVec_mulVec, adjugate_mul, show (of fun i b => D i (φ j (r (aux_sym_5491 m V (I b))))).det = 0 from
    exists_vecMul_eq_zero_iff.1 ⟨fun i => θ (r (aux_sym_5491 m V (I i))), fun z =>
    aux_sym_517 (Derivation.ext fun y => (sp y).trans (sum_eq_zero fun i _ => mul_eq_zero_of_left (congrFun z i) _)),
    funext fun b => (sp _).symm.trans (θ.map_algebraMap ⟨_, _, rfl⟩)⟩, zero_smul, zero_mulVec]

theorem aux_sym_18 (aux_sym_9412 : auxDef_3965) (cm : auxDef_10406) (dp : listProdDef) (aux_sym_8154 : auxDef_692) : auxDef_8735 := by
  rintro T m - V p κ - _ - r - G - R - can cp x s δ Φ φ F d D S aux_sym_1531 hD it hS j l
  obtain ⟨-, g, H⟩ := dp T m m V p κ κ r r G G R R can x s δ Φ φ F
  obtain ⟨χ, c1, c2, aux_sym_10146, -⟩ := aux_sym_8154 T m m V p κ κ r r G G R R can cp cp _ g H
  choose P aux_sym_918 aux_sym_3199 using fun j => hD _ (c1.1 j) (aux_sym_10146 j)
  by_cases z : r (aux_sym_5491 m V l) = 0
  · simp [z, G.1.ne_zero]
  have q := c2 _ (aux_lem_31822 (aux_lem_15369 (a := aux_sym_5491 m V j) (m.aux_sym_7014 _)) (aux_lem_15369 (a := aux_sym_5491 m V l) (m.aux_sym_7014 _)))
  have z' := (map_ne_zero χ).2 z
  have := (R.1 _).2 (it (P j * aux_sym_5491 m V l - P l * aux_sym_5491 m V j) (fun t y => by
    simp only [AddSubgroupClass.coe_sub, Subring.coe_mul, map_sub, map_mul, aux_sym_918 _ t y, aux_sym_5491, aux_sym_2165]; ring) fun y hy => by
      obtain ⟨pt, aux_sym_6313, aux_sym_1028⟩ := hS y hy
      obtain ⟨I, τ, k⟩ := (aux_sym_9412 T m V p G y).1 pt
      obtain ⟨L, _, η, e, h1, h2, h3, -⟩ := aux_sym_240 aux_sym_9412 G R k
      obtain ⟨Ξ, x1, aux_sym_9368⟩ : ∃ Ξ, aux_sym_5586 Ξ r r (List.ofFn φ).prod τ ∧ ∀ f, T.ev y (Ξ f) = T.ev y f := by
        have : ∀ a ∈ List.ofFn φ, ∃ s g Ξ, aux_sym_5800 s g Ξ ∧ s • g • y = y ∧ aux_sym_5586 Ξ r r a τ := List.forall_mem_ofFn_iff.2 fun j => by
          obtain ⟨γ, a, γ', a', b⟩ := aux_sym_1028 j
          have : aux_sym_5800 (s j) (γ' * δ j * γ) (((T.ρ γ'⁻¹).trans (Φ j)).trans (T.ρ γ⁻¹)) := fun x f => by
            rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, aux_eq_lem_303, (F.pf j).pb, aux_eq_lem_303, inv_inv, inv_inv, T.aux_sym_1126, mul_smul, mul_smul]
          exact ⟨_, _, _, this, b, (F.pf j).reg γ a γ' a' _ y I τ this k (b.symm ▸ pt)⟩
        generalize List.ofFn φ = L at this
        induction L with
        | nil => exact ⟨.refl, h3, fun _ => rfl⟩
        | cons a L ih =>
          obtain ⟨⟨s, g, Ξ, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩, h_step_14826, aux_sym_9087, aux_sym_7089⟩ := this a (.head _), ih fun a k => this a (.tail _ k)
          exact ⟨_, cm T m m V p κ κ r r G G R R m κ r _ _ _ _ y I τ _ _ I τ aux_sym_8407 k aux_sym_5404 (aux_sym_6691.symm ▸ k) aux_sym_9087, fun f => by
            rw [AlgEquiv.trans_apply, aux_sym_8407, aux_sym_6691, aux_sym_7089]⟩
      obtain ⟨⟨σ, s1⟩, σ₀, s0⟩ := h2 _ _ x1, h2 _ _ h3
      let ε := (IsLocalRing.residue V).comp ((constantCoeff (σ := Fin (T.n + 1))).comp σ₀)
      have e0 : ∀ a, (constantCoeff (σ₀ a)).1 = T.ev y a.1 := fun a => (congrArg constantCoeff (s0 a).1).trans (k.2.2.1 _)
      have e1 : ∀ a, constantCoeff (σ a) = constantCoeff (σ₀ a) := fun a => Subtype.ext
        ((congrArg constantCoeff (s1 a).1).trans ((k.2.2.1 _).trans ((aux_sym_9368 _).trans (e0 a).symm)))
      have e2 : ∀ a, ε a = 0 ↔ V.valuation (T.ev y a.1) < 1 := fun a => e0 a ▸ aux_iff_lem_1633 _
      have aux_sym_7858 : ∀ i, ε (aux_sym_5491 m V i) ^ p = ε (aux_sym_5491 m V i) := fun i => by
        rw [← sub_eq_zero, ← map_pow, ← map_sub, e2]; simpa [aux_sym_5491] using aux_sym_6313 i
      have a := (aux_iff_lem_1633 _).2 (h1 (σ₀ (P j) ^ p * σ (aux_sym_5491 m V l) - σ₀ (P l) ^ p * σ (aux_sym_5491 m V j)) (by
        rw [map_div₀, map_div₀, div_pow, div_eq_div_iff (pow_ne_zero p z') ((map_ne_zero _).2 z)] at q
        simp only [map_sub, map_mul, map_pow, ← (s0 _).2, ← (s1 _).2, RingHom.one_def, RingHom.id_apply, ← aux_sym_3199]
        linear_combination e (r D) ^ p * (by simpa only [map_mul, map_pow] using congrArg e q :
          e (χ (r (aux_sym_5491 m V j))) ^ p * _ = _ * e (χ (r (aux_sym_5491 m V l))) ^ p)))
      have := Fact.mk G.1
      have := aux_lem_21176 G.1 (aux_sym_10943 G)
      rw [← e2, ← pow_eq_zero_iff G.1.ne_zero, map_sub, map_mul, map_mul, sub_pow_char, mul_pow, mul_pow, aux_sym_7858, aux_sym_7858]
      simp only [map_sub, map_mul, map_pow, e1] at a
      exact a)
  rw [map_sub, map_mul, map_mul, ← aux_sym_3199, ← aux_sym_3199, sub_eq_zero, mul_assoc, mul_assoc, mul_right_inj' aux_sym_1531, mul_comm _ (r (aux_sym_5491 m V j)),
    ← div_eq_div_iff z' z] at this
  rw [← q, map_div₀, this]

end aux_sym_6671.AuxNs64.P
