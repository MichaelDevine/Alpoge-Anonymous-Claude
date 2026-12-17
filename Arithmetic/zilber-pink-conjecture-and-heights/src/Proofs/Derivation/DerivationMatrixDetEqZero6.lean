import Proofs.Matrix.MatrixComplexFilterIff2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7961.P
open Matrix Finset Complex Filter Topology aux_sym_6671.L
open aux_sym_2962 (AuxStruct76)
open AuxNs6498 (aux_decl_38 AuxNs38)
open aux_sym_4702 (aux_sym_4014 aux_sym_6157 AuxNs895)
open aux_sym_298.aux_sym_9507 (aux_mem_lem_2691)
variable {D : AuxStruct54} {K : AuxStruct76 D} {μ : aux_sym_601 K} {n N : ℕ} {c : AuxNs165 μ n} {y : aux_sym_3583 D.n ℝ}
local notation "w243174" => algebraMap ℂ (aux_sym_601.M μ)

theorem aux_sym_357 (aux_sym_7230 : auxDef_1437) (r : c.aux_sym_8954 y) {E₀ : Matrix (Fin N) (Fin D.n) ℂ} (rk : E₀.rank = N) (k : ∀ x, E₀ *ᵥ x = 0 ↔ aux_sym_2312 D x) :
    ∃ (w : Fin N → List (Fin n)) (b : Fin N → Fin n), (of fun i => μ.val y ∘ c.row (w i) (b i)).rank = N ∧
      ∀ x, (∀ i, (w i).length ≤ 1 → (μ.val y ∘ c.row (w i) (b i)) ⬝ᵥ x = 0) → c.AuxNs6495 y 1 x := by
  let v := fun p : List (Fin n) × Fin n => μ.val y ∘ c.row p.1 p.2
  obtain ⟨s₁, a1, -, a2, a3⟩ := exists_linearIndepOn_extension (linearIndepOn_empty ℂ v) (Set.empty_subset {p | p.1.length ≤ 1})
  obtain ⟨s, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := exists_linearIndepOn_extension a3 (t := {p | p.1.length ≤ 2}) fun p h => le_trans (a1 h) one_le_two
  have sp : ∀ (s : Set _) x, (∀ p ∈ s, v p ⬝ᵥ x = 0) → ∀ u ∈ Submodule.span ℂ (v '' s), u ⬝ᵥ x = 0 := fun s x h u m =>
    Submodule.span_induction (by rintro _ ⟨p, a, rfl⟩; exact h p a) (zero_dotProduct x)
      (fun _ _ _ _ a b => by rw [add_dotProduct, a, b, add_zero]) (fun _ _ _ a => by rw [smul_dotProduct, a, smul_zero]) m
  have := LinearIndependent.finite aux_sym_9087
  have := Fintype.ofFinite s
  have aux_sym_2730 := fun x => (((aux_sym_7230 D K μ n c).2 y r).1 x).2.2
  have e : Fintype.card s = N := by
    have a := (of fun p : s => v p).mulVecLin.finrank_range_add_finrank_ker
    rw [show LinearMap.ker (of fun p : s => v p).mulVecLin = LinearMap.ker E₀.mulVecLin from Submodule.ext fun x =>
      ⟨fun h => (k x).2 ((aux_sym_2730 x).1 fun w b l => sp s x (fun p m => congrFun h ⟨p, m⟩) _ (aux_sym_5404 ⟨(w, b), l, rfl⟩)),
        fun h => funext fun p => (aux_sym_2730 x).2 ((k x).1 h) _ _ (aux_sym_8407 p.2)⟩, ← E₀.mulVecLin.finrank_range_add_finrank_ker] at a
    exact (LinearIndependent.rank_matrix (M := of fun p : s => v p) aux_sym_9087).symm.trans ((add_right_cancel a).trans rk)
  let q := (Fintype.equivFinOfCardEq e).symm
  exact ⟨fun i => (q i).1.1, fun i => (q i).1.2, (LinearIndependent.rank_matrix (M := of fun i => v (q i))
    (LinearIndependent.comp aux_sym_9087 q q.injective)).trans (Fintype.card_fin N), fun x h w b l => sp s₁ x (fun p m => by
      simpa using h (q.symm ⟨p, aux_sym_6691 m⟩) (by simpa using a1 m)) _ (a2 ⟨(w, b), l, rfl⟩)⟩

theorem of_matrix_lem_244 {F : Type} [Field F] {s : Fin N → aux_sym_5046 N F} {E : Matrix (Fin N) (Fin D.n) F} {Y : Matrix (Fin D.n) (Fin N) F}
    (e : E * Y = 1)
    (h : ∀ x, E * ad D.L F x = aux_decl_296 s (E *ᵥ x) * E) : Lie s := by
  have a : ∀ j, E * ad D.L F (Y *ᵥ Pi.single j 1) = s j * E := fun j => by rw [h, mulVec_mulVec, e, one_mulVec, aux_eq_lem_2585]
  have b : ∀ i j, E *ᵥ ad D.L F (Y *ᵥ Pi.single i 1) *ᵥ Y *ᵥ Pi.single j 1 = (s i)ᵀ j := fun i j => by
    rw [mulVec_mulVec, a, mulVec_mulVec, Matrix.mul_assoc, e, mul_one, mulVec_single_one]; rfl
  refine ⟨fun i j k => congrFun ((b i j).symm.trans (show _ = -(s j)ᵀ i by rw [aux_eq_lem_10312, mulVec_neg, b])) k, fun i j => ?_⟩
  have := congrArg (· * Y) (h (ad D.L F (Y *ᵥ Pi.single i 1) *ᵥ Y *ᵥ Pi.single j 1))
  simp only [b, aux_eq_lem_5927, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc E, a, Matrix.mul_assoc (s _), Matrix.mul_assoc (aux_decl_296 _ _),
    e, mul_one] at this
  exact this

theorem gen (ch : aux_sym_6671.N.aux_sym_8136) (aux_sym_1524 : aux_sym_6671.N.auxDef_11238) (va : auxDef_663) (aux_sym_7230 : auxDef_1437) (aux_sym_5026 : auxDef_4220) : aux_sym_8992 :=
    fun T D o m K μ ψ n a c x L aux_sym_3262 hc aux_sym_5923 aux_sym_3354 hL s E₀ ⟨_, ⟨rk, _, k, _⟩, _⟩ => by
  have r := aux_sym_5923 x aux_sym_3354
  have hy := r.1
  have aux_sym_3336 := (aux_sym_7230 D K μ n c).1
  have aux_sym_7353 := fun y r => ((aux_sym_7230 D K μ n c).2 y r).1
  obtain ⟨w, b, v1, v2⟩ := aux_sym_357 aux_sym_7230 r rk k
  obtain ⟨X, hX⟩ := matrix_eq_lem_2 rk
  obtain ⟨𝓔, h_step_34279⟩ : ∃ 𝓔, 𝓔 = of fun i => c.row (w i) (b i) := ⟨_, rfl⟩
  have ev : ∀ y, c.aux_sym_8954 y → AuxNs3395 μ y 𝓔 (of fun i => μ.val y ∘ c.row (w i) (b i)) := fun y r i j => h_step_34279 ▸ ⟨aux_sym_7001 r _ _ j, rfl⟩
  have aux_sym_4128 : ∀ j, aux_sym_2312 D ((1 - X * E₀ : aux_sym_5046 D.n ℂ)ᵀ j) := fun j => (k _).1 (funext fun i => congrFun (congrFun
    (show E₀ * (1 - X * E₀ : aux_sym_5046 D.n ℂ) = 0 by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, hX, Matrix.one_mul, Matrix.mul_one, sub_self]) i) j)
  have aux_sym_10513 : ∀ u e, c.row u e ᵥ* (X.map (algebraMap ℂ μ.M) * E₀.map (algebraMap ℂ μ.M)) = c.row u e := fun u e => by
    have : c.row u e ᵥ* (algebraMap ℂ μ.M).mapMatrix (1 - X * E₀) = 0 := funext fun j => aux_sym_3336 _ (aux_sym_4128 j) u e
    rwa [map_sub, map_one, vecMul_sub, vecMul_one, sub_eq_zero, eq_comm, RingHom.mapMatrix_apply, Matrix.map_mul] at this
  have ex : 𝓔 * (X.map (algebraMap ℂ μ.M) * E₀.map (algebraMap ℂ μ.M)) = 𝓔 := h_step_34279 ▸ Matrix.ext fun i => congrFun (aux_sym_10513 _ _)
  have e0 := ev _ r
  generalize hV : (of fun i => μ.val (o.pr x) ∘ c.row (w i) (b i)) = V at v1 e0
  have d : (V * X).det ≠ 0 := by
    obtain ⟨X', e⟩ := matrix_eq_lem_2 v1
    have := e0.mul hy ((AuxNs3395.const hy X).mul hy (AuxNs3395.const hy E₀))
    rw [ex] at this
    rw [Matrix.ext fun i j => (e0 i j).2.symm.trans (this i j).2, ← Matrix.mul_assoc, Matrix.mul_assoc] at e
    exact (isUnit_det_of_right_inverse e).ne_zero
  obtain ⟨u, gi⟩ := (e0.mul hy (AuxNs3395.const hy X)).aux_decl_130 hy d
  have aux_sym_7699 := (AuxNs3395.const hy X).mul hy gi
  have aux_sym_2778 := (Matrix.mul_assoc _ _ _).symm.trans (mul_nonsing_inv _ u)
  have aux_sym_3129 := (Matrix.mul_assoc _ _ _).symm.trans (mul_nonsing_inv _ d.isUnit)
  have y2 : ∀ u e, (c.row u e ᵥ* (X.map (algebraMap ℂ μ.M) * (𝓔 * X.map (algebraMap ℂ μ.M))⁻¹)) ᵥ* 𝓔 = c.row u e := fun _ e => by
    rw [vecMul_vecMul, Matrix.mul_assoc, show (𝓔 * X.map (algebraMap ℂ μ.M))⁻¹ * 𝓔 = E₀.map (algebraMap ℂ μ.M) from
      (congrArg ((𝓔 * X.map (algebraMap ℂ μ.M))⁻¹ * ·) ex.symm).trans (by
      rw [← Matrix.mul_assoc 𝓔, Matrix.nonsing_inv_mul_cancel_left _ _ u]), aux_sym_10513]
  generalize X.map (algebraMap ℂ μ.M) * (𝓔 * X.map (algebraMap ℂ μ.M))⁻¹ = Y at aux_sym_7699 aux_sym_2778 y2
  generalize X * (V * X)⁻¹ = Y₀ at aux_sym_7699 aux_sym_3129
  have un : ∀ {p q : aux_sym_3583 s.N μ.M}, p ᵥ* 𝓔 = q ᵥ* 𝓔 → p = q := fun h => by
    simpa only [vecMul_vecMul, aux_sym_2778, vecMul_one] using congrArg (· ᵥ* Y) h
  have aux_sym_3782 : ∀ {ι : Type} {p q : Matrix ι (Fin s.N) μ.M}, p * 𝓔 = q * 𝓔 → p = q := fun h => Matrix.ext fun i => congrFun (un (congrFun h i))
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = ψ.comp L.subtype := ⟨_, rfl⟩
  have aux_sym_9241 : ∀ u e, ∃ ρ : aux_sym_3583 s.N L, (φ ∘ ρ) ᵥ* 𝓔 = c.row u e := fun u e => by
    obtain ⟨l, z, g, f, li, ⟨i, aux_sym_6713⟩, h⟩ := aux_decl_412 aux_sym_3262 hL (c.row u e ᵥ* Y) fun j =>
      ⟨(aux_sym_9184.aux_decl_262 hy (fun k => ⟨aux_sym_7001 r u e k, rfl⟩) fun k => aux_sym_7699 k j).1, fun γ p π q => congrFun (un (p := π ∘ _) (by
        have fx := eq_of_det_alg_hom_lem (c := c) (det_lem_41 γ) q fun b => (hc b).1 ▸ aux_eq_lem_3427 aux_sym_3262 va p q (aux_exists_lem_87 a aux_sym_3354 b).choose_spec
        have h_step_20013 : 𝓔.map π * (aux_decl_38 (o.mat γ)).map (algebraMap ℂ μ.M) = 𝓔 := h_step_34279 ▸ Matrix.ext fun i => congrFun (fx _ _)
        rw [y2]
        refine ((congrArg _ h_step_20013.symm).trans (vecMul_vecMul _ _ _).symm).trans (Eq.trans (congrArg (· ᵥ* _) ?_) (fx u e))
        exact funext fun k => ((π : μ.M →+* μ.M).map_vecMul _ _ k).symm.trans (congrArg π (congrFun (y2 u e) k)))) j⟩
    have := aux_sym_5026 T D o m K μ ψ n a c x L aux_sym_3262 hc aux_sym_5923 aux_sym_3354 hL _ (Option (Fin s.N)) z (fun i j => j.elim (-g i) (f i))
      (fun j => j.elim u w) (fun j => j.elim e b) li (by
        simp only [Fintype.sum_option, Option.elim, smul_add, sum_add_distrib, smul_sum, ← smul_assoc, Subring.coe_neg, map_neg,
          smul_neg, neg_smul, sum_neg_distrib, ← sum_smul]
        rw [sum_comm, neg_add_eq_zero]
        simp only [← sum_smul, ← h, mul_comm _ (∑ _, _), mul_smul, ← smul_sum]
        exact congrArg _ ((y2 u e).symm.trans (h_step_34279 ▸ vecMul_eq_sum _ _))) i
    simp only [Fintype.sum_option, Option.elim, Subring.coe_neg, map_neg, neg_smul, neg_add_eq_zero] at this
    refine ⟨fun j => ⟨_, aux_lem_33411 aux_sym_3262 hL va _ aux_sym_6713⟩ * f i j, ?_⟩
    rw [vecMul_eq_sum, ← inv_smul_smul₀ (fun z => aux_sym_6713 (z ▸ (aux_sym_9184.aux_sym_256 hy).2) : ψ (g i) ≠ 0) (c.row u e), this, smul_sum, h_step_34279, hφ]
    exact sum_congr rfl fun j _ => by simp [mul_smul]; rfl
  choose ρ hρ using aux_sym_9241
  obtain ⟨S, hS⟩ := aux_sym (μ := μ) hy
  have nb := eventually_nhds_lem_2 r
  have aux_sym_4428 : ∀ y, c.aux_sym_8954 y → ∀ x, D.aux_sym_68 y *ᵥ x = x → c.AuxNs6495 y 1 x := fun y r x e =>
    (aux_sym_7353 y r x).2.1.2 fun _ _ => by rw [e, sub_self, mulVec_zero]
  have h_step_6638 : ∀ u e i, u.length ≤ 1 → ¬(w i).length ≤ 1 → φ (ρ u e i) = 0 := fun u e i l l' => by
    classical
    have aux_sym_6829 := aux_sym_10665.P.aux_lem_6142 ch aux_sym_1524 hy
    have aux_sym_1369 : ∀ u e i, u.length ≤ 1 → c.row u e ⬝ᵥ (S * ((aux_sym_10665.P.E D (o.pr x))⁻¹ * D.aux_sym_68 (o.pr x) * Y₀).map (algebraMap ℂ μ.M))ᵀ i = 0 :=
      fun u e i l => aux_eq_lem_10933 hy (nb.mono fun y r => ⟨_, aux_sym_9184.aux_decl_262 r.1 (fun k => ⟨aux_sym_7001 r u e k, rfl⟩) fun k =>
        (hS y r.1).mul r.1 (.const r.1 _) k i, (congrArg (aux_sym_9184 μ y 0) (aux_sym_4428 y r _ (funext fun k => congrFun (congrFun (show D.aux_sym_68 y *
          (aux_sym_10665.P.E D y * ((aux_sym_10665.P.E D (o.pr x))⁻¹ * D.aux_sym_68 (o.pr x) * Y₀)) = aux_sym_10665.P.E D y * ((aux_sym_10665.P.E D (o.pr x))⁻¹ * D.aux_sym_68 (o.pr x) * Y₀) by
            rw [← aux_sym_6829.b, Matrix.mul_assoc (D.aux_sym_68 D.y₀), ← Matrix.mul_assoc (aux_sym_10665.P.E D y), ← Matrix.mul_assoc (D.aux_sym_68 y),
              (aux_sym_10665.P.aux_lem_6142 ch aux_sym_1524 r.1).a]) k) i) u e l)).mpr (aux_sym_9184.aux_sym_256 r.1)⟩)
    have h_step_53618 := e0.mul hy ((hS _ hy).mul hy (.const hy ((aux_sym_10665.P.E D (o.pr x))⁻¹ * D.aux_sym_68 (o.pr x) * Y₀)))
    rw [Matrix.mul_assoc _⁻¹, Matrix.mul_nonsing_inv_cancel_left _ _ aux_sym_6829.u, ← Matrix.mul_assoc _⁻¹] at h_step_53618
    generalize S * ((aux_sym_10665.P.E D (o.pr x))⁻¹ * D.aux_sym_68 (o.pr x) * Y₀).map (algebraMap ℂ μ.M) = H at aux_sym_1369 h_step_53618
    have q : AuxNs3395 μ (o.pr x) (of fun j i => if (w i).length ≤ 1 then (1 : aux_sym_5046 s.N μ.M) j i else (𝓔 * H) j i) 1 := fun j i => by
      rw [of_apply]
      split_ifs with t
      · exact AuxNs3395.aux_sym_62 hy j i
      have := (aux_sym_7353 _ r (Y₀ᵀ i)).2.1.1 (v2 _ fun j p => (congrFun (congrFun (hV ▸ aux_sym_3129 :) j) i).trans (one_apply_ne fun e => t (e ▸ p)))
      have := (of_complex_list_lem r (w j) (b j) _).2.symm.trans ((congrArg _ ((aux_eq_lem_12431 c _ _ _).symm.trans (aux_sym_3336 _ this _ _))).trans (aux_sym_9184.aux_sym_256 hy).2)
      rw [dotProduct_sub, sub_eq_zero] at this
      rw [← aux_sym_3129]
      subst hV
      exact (congrArg (aux_sym_9184 μ _ _) this).mpr (h_step_53618 j i)
    have := congrFun (eq_zero_of_vecMul_eq_zero (q.aux_decl_130 hy (by simp)).1.ne_zero
      (v := fun j => if (w j).length ≤ 1 then 0 else φ (ρ u e j)) (funext fun i => by
        by_cases t : (w i).length ≤ 1
        · simp [vecMul, dotProduct, t, one_apply]
        · refine Eq.trans ?_ ((congrFun (vecMul_vecMul (φ ∘ ρ u e) 𝓔 H) i).symm.trans
            (hρ u e ▸ aux_sym_1369 u e i l))
          simp only [vecMul, dotProduct, of_apply, if_neg t]
          refine sum_congr rfl fun j _ => ?_
          split_ifs with t'
          · rw [zero_mul, show (𝓔 * H) j i = 0 from h_step_34279 ▸ aux_sym_1369 _ _ i t', mul_zero]
          · rfl)) i
    rwa [if_neg l'] at this
  have η : ∀ u e, u.length ≤ 1 → c.row u e ⬝ᵥ S *ᵥ (algebraMap ℂ μ.M ∘ (-I • aux_sym_135 D.y₀)) = if u = [e] then -1 else 0 := fun u e l =>
    aux_eq_lem_10933 hy (nb.mono fun y r => ⟨_, aux_sym_9184.aux_decl_262 r.1 (fun k => ⟨aux_sym_7001 r u e k, rfl⟩) fun k =>
      aux_sym_9184.aux_decl_262 r.1 (hS y r.1 k) fun j => aux_sym_9184.const r.1 _, by
        have t := aux_sym_4428 y r _ (aux_sym_10665.P.aux_sym_7565 ch aux_sym_1524 r.1).2.1.2 u e l
        rw [dotProduct_sub, sub_eq_zero] at t
        change aux_sym_9184 μ y _ ((μ.val y ∘ c.row u e) ⬝ᵥ aux_sym_10665.P.E D y *ᵥ (-I • aux_sym_135 D.y₀))
        rw [mulVec_smul, dotProduct_smul, ← t]
        match u, l with
        | [], _ =>
          rw [(aux_sym_7353 y r _).1.2 (by simp [aux_sym_298.aux_sym_9507.aux_eq_lem_4368, show D.aux_sym_905 y *ᵥ aux_sym_135 y = 0 from funext fun k =>
            CharZero.eq_neg_self_iff.1 (congrFun (aux_eq_lem_10312 (aux_sym_135 y) (aux_sym_135 y)) k)]) [] e le_rfl]
          simpa using aux_sym_9184.aux_sym_256 r.1
        | [i], _ =>
          rw [((aux_sym_7230 D K μ n c).2 y r).2]
          by_cases t : i = e
          · simpa [t] using (aux_sym_9184.aux_sym_62 r.1).aux_sym_191 r.1
          · simpa [t] using aux_sym_9184.aux_sym_256 r.1⟩)
  obtain ⟨h, hh⟩ : ∃ h : aux_sym_3583 s.N L, ∀ u e, u.length ≤ 1 → (φ ∘ ρ u e) ⬝ᵥ (φ ∘ h) = if u = [e] then -1 else 0 :=
    ⟨fun i => if w i = [b i] then -1 else 0, fun u e l => by
      rw [← η u e l, ← hρ, ← dotProduct_mulVec]
      refine sum_congr rfl fun i _ => ?_
      by_cases t : (w i).length ≤ 1
      · exact congrArg _ ((apply_ite φ _ _ _).trans (by rw [map_neg, map_one, map_zero, ← η _ _ t, h_step_34279]; rfl))
      · simp [h_step_6638 u e i l t]⟩
  have st : ∀ i (f : L), a.d i f ∈ L := fun i f => (hL _).2 ((((va T).2.2 m n).2 a).2 x aux_sym_3354 i _ _ ((hL _).1 f.2).choose_spec)
  let aux_sym_5214 : Fin n → Derivation ℤ L L := fun i => .mk' (AddMonoidHom.mk' (fun f : L => (⟨_, st i f⟩ : L)) fun f g =>
    Subtype.ext (map_add (a.d i) f.1 g.1)).toIntLinearMap fun f g => by ext; exact (a.d i).leibniz f.1 g.1
  have h_step_7180 : ∀ i f, φ (aux_sym_5214 i f) = c.δ i (φ f) := fun i f => hφ ▸ (hc i).2 f
  let δ := fun i => (c.δ i).restrictScalars ℤ
  let Γ := fun i => of fun j => ρ (i :: w j) (b j)
  have aux_sym_6275 : ∀ i, 𝓔.map (δ i) = (Γ i).map φ * 𝓔 := fun i => Matrix.ext fun j k =>
    (congrArg (fun M => c.δ i (M j k)) h_step_34279).trans (congrFun (hρ (i :: w j) (b j)) k).symm
  have aux_sym_1028 : ∀ u e, ∃ t : aux_sym_5046 s.N L, (of fun p q => c.row u e ⬝ᵥ (algebraMap ℂ μ.M ∘ (ad D.L ℂ (Pi.single p 1) *ᵥ Pi.single q 1))) =
      𝓔ᵀ * (t.map φ * 𝓔) := fun u e => by
    induction u with
    | nil =>
      refine ⟨(of fun i => ρ [i] e)ᵀ * of (ρ []) - (of (ρ []))ᵀ * of fun i => ρ [i] e, ?_⟩
      have a1 : (of fun i => ρ [i] e).map φ * 𝓔 = of fun i => c.row [i] e := Matrix.ext fun i => congrFun (hρ _ _)
      have a0 : (of (ρ [])).map φ * 𝓔 = of (c.row []) := Matrix.ext fun i => congrFun (hρ _ _)
      simp only [Matrix.map_sub _ (map_sub φ), Matrix.map_mul, transpose_map, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
        a0, a1, ← Matrix.mul_assoc 𝓔ᵀ, ← transpose_mul]
      ext p q
      have := μ.aux_sym_1028 (Pi.single p 1) (Pi.single q 1) (c.t e)
      rw [c.ch, c.ch (Pi.single q 1) (μ.ξ _ _)] at this
      simp only [of_apply, aux_eq_lem_12431, Matrix.sub_apply, mul_apply, transpose_apply, AuxNs165.row, List.foldr, mul_comm (c.δ _ _)]
      linear_combination this
    | cons i u ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨(Γ i)ᵀ * t + (t.map (aux_sym_5214 i) + t * Γ i), ?_⟩
      have := congrArg (·.map (δ i)) ht
      simp only [of_matrix_lem_57, transpose_map, aux_sym_6275] at this
      simp only [Matrix.map_add _ (map_add φ), Matrix.map_mul, transpose_map, Matrix.add_mul, Matrix.mul_add 𝓔ᵀ (_ * _ * _),
        show (t.map (aux_sym_5214 i)).map φ = (t.map φ).map (δ i) from Matrix.ext fun _ _ => h_step_7180 _ _]
      refine Eq.trans (Matrix.ext fun p q => by simp only [of_apply, map_apply, aux_eq_lem_12431]; rfl) (this.trans ?_)
      simp only [transpose_mul, Matrix.mul_assoc]
  choose t ht using fun i => aux_sym_1028 (w i) (b i)
  let P : aux_sym_6279 L s.N n := ⟨fun b => ⟨_, (hL _).2 (aux_exists_lem_87 a aux_sym_3354 b)⟩, aux_sym_5214, fun j => of fun i => t i j, h, Γ, of (ρ []), 0⟩
  have lm : ∀ z, 𝓔 * ad D.L μ.M z = P.ad φ (𝓔 *ᵥ z) * 𝓔 := of_matrix_lem_320 fun p => Matrix.ext fun i q => by
    refine Eq.trans ?_ ((congrFun (congrFun (ht i) p) q).trans ?_)
    · rw [h_step_34279]
      change ∑ k, c.row (w i) (b i) k * _ = ∑ k, c.row (w i) (b i) k * _
      simp [ad, Pi.single_apply]
    · simp only [mul_apply, aux_decl_296, Matrix.sum_apply, sum_mul, mul_sum, mulVec_single_one]
      exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm)
  have re : Real c P φ 𝓔 := ⟨fun i => ⟨hφ ▸ (hc i).1, h_step_7180 i, hρ [] i, aux_sym_6275 i⟩, eq_of_matrix_lem_921 aux_sym_2778, lm⟩
  have h_step_22254 : ∀ u e, φ ∘ P.aux_sym_3864 u e = φ ∘ ρ u e := fun u e => un ((eq_of_ring_hom_list_lem_2 re u e).trans (hρ u e).symm)
  have inj : Function.Injective φ := hφ ▸ ψ.injective.comp Subtype.val_injective
  have one : ∀ i, φ ∘ P.aux_sym_3864 (w i) (b i) = Pi.single i 1 := fun i => un (by rw [eq_of_ring_hom_list_lem_2 re, single_one_vecMul, h_step_34279]; rfl)
  let P' : aux_sym_6279 μ.M s.N n := ⟨c.t, δ, fun i => (P.c i).map φ, φ ∘ h, fun i => (Γ i).map φ, P.l.map φ, 0⟩
  have up : P.aux_sym_10408 φ ∅ P' := ⟨rfl, rfl, fun _ => rfl, by simp, fun i => ⟨(re.co i).1.symm, rfl, fun f => (h_step_7180 i f).symm⟩⟩
  refine ⟨P, 𝓔, of_submodule_lem_16 up inj ⟨fun i j => ⟨c.dt i j, aux_eq_lem_6951 c i j⟩, of_matrix_lem_244 aux_sym_2778 lm, ?_, fun i j => aux_sym_3782 ?_, fun i j => aux_sym_3782 ?_,
    fun i e => by rw [← eq_of_list_lem_8 up, h_step_22254]; simpa using hh [i] e le_rfl, eq_top_iff.2 fun v _ => pi_eq_sum_univ' v ▸ sum_mem fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, (one i).symm.trans (eq_of_list_lem_8 up _ _)⟩)⟩ fun i => Submodule.subset_span
        ⟨_, _, funext fun k => inj (Eq.trans (by simp [Pi.single_apply, apply_ite φ]) (congrFun (one i) k).symm)⟩,
    fun _ => ⟨rfl, fun _ => rfl⟩, hφ ▸ re⟩
  · have z : ∀ u e, c.row u e ⬝ᵥ Y *ᵥ (φ ∘ h) = (φ ∘ ρ u e) ⬝ᵥ (φ ∘ h) := fun u e => by
      rw [← hρ, ← dotProduct_mulVec, mulVec_mulVec, aux_sym_2778, one_mulVec]
    obtain ⟨g1, g2, -⟩ := aux_sym_10594 c aux_sym_1524 aux_sym_7230 (ζ := Y *ᵥ (φ ∘ h)) (fun e => by rw [z]; simpa using hh [] e zero_le_one)
      fun i e => by rw [z]; simpa using hh [i] e le_rfl
    have e : aux_decl_296 P'.c P'.h * 𝓔 = 𝓔 * ad D.L μ.M (Y *ᵥ (φ ∘ h)) := by rw [lm, mulVec_mulVec, aux_sym_2778, one_mulVec]; rfl
    refine ⟨aux_sym_3782 ?_, aux_sym_3782 (Matrix.ext fun i => congrFun ?_)⟩
    · rw [pow_three, Matrix.mul_assoc, Matrix.mul_assoc, e, ← Matrix.mul_assoc _ 𝓔, e, Matrix.mul_assoc 𝓔, ← Matrix.mul_assoc _ 𝓔, e,
        Matrix.mul_assoc, ← pow_three, h_step_34279]
      exact Matrix.ext fun i => congrFun (g1 _ _)
    · rw [Matrix.mul_assoc, e, Matrix.neg_mul]
      exact (vecMul_vecMul _ _ _).symm.trans (((congrArg (· ᵥ* _) (hρ [] i)).trans (g2 i)).trans (congrArg _ (hρ [] i).symm))
  · have e : ∀ p, P'.Γ i * aux_decl_296 P'.c (𝓔 *ᵥ Pi.single p 1) - aux_decl_296 P'.c (𝓔 *ᵥ Pi.single p 1) * P'.Γ i = aux_decl_296 (fun j => (P'.c j).map (δ i))
        (𝓔 *ᵥ Pi.single p 1) + aux_decl_296 P'.c (P'.Γ i *ᵥ 𝓔 *ᵥ Pi.single p 1) := fun p => aux_sym_3782 (by
      have := congrArg (·.map (δ i)) (lm (Pi.single p 1))
      simp only [of_matrix_lem_57, aux_eq_lem_14238, aux_sym_6279.ad, aux_decl_296, sum_eq_of_matrix_lem_17, aux_sym_6275] at this
      rw [show δ i ∘ Pi.single p (1 : μ.M) = 0 from funext fun k => by simp [Pi.single_apply, apply_ite (δ i)], aux_eq_zero_lem_1359,
        Matrix.mul_zero, add_zero, Matrix.mul_assoc, lm, ← Matrix.mul_assoc, ← Matrix.mul_assoc] at this
      rw [Matrix.sub_mul, sub_eq_iff_eq_add, add_comm (aux_decl_296 _ _), mulVec_mulVec, ← aux_sym_6275, mulVec_single_one (𝓔.map _)]
      simp only [mulVec_single_one] at this ⊢
      exact this)
    have f : ∀ z, P'.Γ i * aux_decl_296 P'.c (𝓔 *ᵥ z) - aux_decl_296 P'.c (𝓔 *ᵥ z) * P'.Γ i =
        aux_decl_296 (fun j => (P'.c j).map (δ i)) (𝓔 *ᵥ z) + aux_decl_296 P'.c (P'.Γ i *ᵥ 𝓔 *ᵥ z) := fun z => by
      rw [pi_eq_sum_univ' z]
      simp only [aux_eq_lem_7228, mulVec_sum, mulVec_smul, map_sum, map_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
        Matrix.smul_mul, ← sum_sub_distrib, ← sum_add_distrib, ← smul_sub, ← smul_add]
      exact sum_congr rfl fun p _ => congrArg _ (e p)
    have := f (Y *ᵥ Pi.single j 1)
    rw [mulVec_mulVec, aux_sym_2778, one_mulVec, aux_eq_lem_2585, aux_eq_lem_2585, mulVec_single_one] at this
    exact congrArg (· * 𝓔) this
  · have e : (𝓔.map (δ j)).map (δ i) = (𝓔.map (δ i)).map (δ j) := Matrix.ext fun _ _ => aux_eq_lem_6951 c i j _
    simp only [aux_sym_6275, of_matrix_lem_57, ← Matrix.mul_assoc] at e
    rw [Matrix.sub_mul, Matrix.sub_mul, sub_eq_sub_iff_add_eq_add]
    exact e.trans (add_comm _ _)

end aux_sym_6671.aux_sym_7961.P
