import Proofs.Derivation.DerivationMvpolyPolyDefs7

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.C.J
open Matrix aux_sym_6671 aux_sym_6671.aux_sym_7961
open K (aux_sym_2733 aux_sym_10768 aux_sym_6872 aux_sym_5)
open aux_sym_4702 (aux_sym_6157 AuxNs895 Is aux_sym_4014)
open AuxNs6498 (aux_decl_38)
open M (aux_sym_6799 aux_sym_67 AuxStruct27 aux_sym_5458 AuxNs367)
variable {F : ℕ → ℕ} (H : aux_sym_10496 F) {T : aux_sym_6157} {D : AuxStruct54} {o : AuxNs895 T D} {m : T.aux_sym_6412} {K : aux_sym_2962.AuxStruct76 D} {μ : aux_sym_601 K} {ψ : T.F →+* μ.M} (aux_sym_3262 : aux_decl_878 μ o m ψ)
  {n N R : ℕ} {a : AuxStruct245 m n} {c : aux_sym_7961.AuxNs165 μ n} (hc : ∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f)) {x ξ : T.X} {ε : T.F →+* ℂ}
  {g : T.G} {π : T.F →+* T.F} {π' : μ.M ≃ₐ[ℂ] μ.M} (pl : μ.AuxNs1905 (o.mat g) π') (h_step_7060 : ∀ f, ψ (π f) = π' (ψ f))
  {κ : aux_sym_7815 n → aux_sym_7815 n → T.F} {j : Matrix (aux_sym_7815 n) (Fin N) T.F} {w : Fin N → List (Fin n)} {b : Fin N → Fin n} {I : aux_sym_6119 (aux_sym_7815 n) n N}
variable (I w b) in
def aux_sym_2924 : Prop := (I.aux_sym_8270 = fun i u u' => aux_sym_197 u' = i :: aux_sym_197 u ∧ u'.2 = u.2) ∧ (I.z = fun b => (fun _ => none, b)) ∧
  ∀ k, aux_sym_197 (I.β k) = w k ∧ (I.β k).2 = b k
theorem aux_exists_lem_241 (h : ∀ i, (w i).length ≤ 2) (b : Fin N → Fin n) : ∃ I, aux_sym_2924 w b I := by
  choose β h1 h2 using fun k => list_le_lem_7 (w k) (Nat.le_succ_of_le (h k)) (b k)
  choose aux_sym_10214 h3 h4 using fun l k => list_le_lem_7 (l :: w k) (Nat.succ_le_succ (h k)) (b k)
  exact ⟨⟨_, _, β, aux_sym_10214, fun l k => show aux_sym_197 (aux_sym_10214 l k) = l :: aux_sym_197 (β k) ∧ (aux_sym_10214 l k).2 = (β k).2 by rw [h1, h2, h3, h4]; exact ⟨rfl, rfl⟩⟩,
    rfl, rfl, fun k => ⟨h1 k, h2 k⟩⟩
include hc h_step_7060 in
theorem aux_sym_121 {Γ e} : AuxNs4661 I (fun o => (j.map (aux_decl_10 π a.d o)).map ψ) (ψ ∘ aux_sym_4128 a.d κ (π ∘ a.t)) Γ e ↔
    AuxNs4661 I (fun o => (j.map ψ).map (aux_decl_10 π'.toRingHom (fun i => (c.δ i).restrictScalars ℤ) o))
      (aux_sym_4128 (fun i => (c.δ i).restrictScalars ℤ) ((of κ).map ψ) fun b => π' (c.t b)) Γ e := by
  refine iff_of_eq (congrArg₂ (AuxNs4661 I · · Γ e) (funext fun o => Matrix.ext fun u i => ?_) (funext fun i => ?_))
  · rcases o with (_ | _) | l
    exacts [rfl, h_step_7060 _, (hc l).2 _]
  · rcases i with ⟨_ | l, u, v⟩ | ⟨p, l⟩
    exacts [rfl, (hc l).2 _, ((hc l).2 _).trans (congrArg (c.δ l) ((h_step_7060 _).trans (congrArg π' (hc p).1)))]
include hc pl h_step_7060 in
theorem exists_of_matrix_alg_hom_lem (wi : aux_sym_2924 w b I) {V : Matrix (Fin N) (Fin D.n) μ.M} {W : Matrix (Fin D.n) (Fin N) μ.M}
    (aux_sym_10603 : j.map ψ * V = of fun u => c.row (aux_sym_197 u) u.2) (aux_sym_3482 : V * W = 1) (hκ : ∀ u, (π' ∘ c.row (aux_sym_197 u) u.2) ᵥ*
      (aux_decl_38 (o.mat g)).map (algebraMap ℂ μ.M) = ∑ v, ψ (κ u v) • c.row (aux_sym_197 v) v.2) :
    ∃ Γ e, AuxNs4661 I (fun o => (j.map (aux_decl_10 π a.d o)).map ψ) (ψ ∘ aux_sym_4128 a.d κ (π ∘ a.t)) Γ e := by
  have k : ∀ u, (π' ∘ c.row (aux_sym_197 u) u.2) ᵥ* (aux_decl_38 (o.mat g)).map (algebraMap ℂ μ.M) =
      ((of κ).map ψ * of fun u : aux_sym_7815 n => c.row (aux_sym_197 u) u.2) u := fun u =>
    (hκ u).trans (vecMul_eq_sum ((of κ).map ψ u) (of fun u : aux_sym_7815 n => c.row (aux_sym_197 u) u.2)).symm
  have aux_sym_6806 := fun u => (k u).symm.trans (P.alg_hom_complex_eq_of_det_lem c (P.det_lem_41 g) pl (aux_sym_197 u) u.2).symm
  simp only [aux_sym_121 hc h_step_7060]
  refine aux_decl_513 (g := (aux_decl_38 (o.mat g)).map (algebraMap ℂ μ.M)) aux_sym_10603 aux_sym_3482 (fun i u u' h => ?_) (funext k) (fun p => ?_) fun i r => ?_
  · rw [wi.1] at h
    change c.δ i ∘ c.row (aux_sym_197 u) u.2 = c.row (aux_sym_197 u') u'.2
    rw [h.1, h.2]
    rfl
  · rw [aux_sym_6806, wi.2.1]
    exact P.sum_lem_72 (c := c) (c' := P.pull c (P.det_lem_41 g) pl) p
  · refine (congrArg (c.δ i ∘ ·) (aux_sym_6806 (I.β r))).trans ((P.sum_eq_lem_733 (c := P.pull c (P.det_lem_41 g) pl) (c' := c) i _).trans
      (Finset.sum_congr rfl fun l _ => ?_))
    have h := I.h l r
    rw [wi.1] at h
    rw [aux_sym_6806, h.1, h.2]
    rfl
include aux_sym_3262 hc pl h_step_7060 in
theorem aux_decl_257 (aux_sym_6015 : auxDef_2013) (wi : aux_sym_2924 w b I) (iso : D.AuxNs199 D (o.mat g)) (aux_sym_10648 : aux_sym_7106 D (o.mat g) (o.pr x)) (aux_sym_5923 : c.aux_sym_8954 (o.pr x)) (hx : a.AuxStruct101 x)
    (aux_sym_1850 : ∀ f z, Val m.Γ x f z → auxDef_9257 (ψ f)) (h_step_38665 : ∀ u v, ∃ z, Val ⊥ x (κ u v) z) {v : Matrix (aux_sym_7815 n) (Fin N) ℂ}
    (aux_sym_6589 : ∀ u i, Val m.Γ x (j u i) (v u i)) (aux_sym_3836 : aux_sym_2428 I v) (q : Qq I (fun o => (j.map (aux_decl_10 π a.d o)).map ε, ε ∘ aux_sym_4128 a.d κ (π ∘ a.t))) :
    ∃ Z : aux_sym_5046 N T.F, Z * j.submatrix I.β id = 1 ∧ ((j * Z).map ψ * of fun i => c.row (w i) (b i)) = of fun u => c.row (aux_sym_197 u) u.2 := by
  have h_step_36118 : ∀ f z, Val ⊥ x f z → Val ⊥ x (π f) z := fun f z h => by
    rw [aux_sym_3262.val] at h ⊢
    have k := (pl (ψ f)).2 _ aux_sym_5923.1
    rw [aux_sym_10648.1] at k
    rw [h_step_7060]
    exact ⟨k.1.2 h.1, (k.2 (k.1.2 h.1)).trans h.2⟩
  have h_step_9255 : ∀ i f, (∃ z, Val ⊥ x f z) → ∃ z, Val ⊥ x (a.d i f) z := fun i f ⟨z, h⟩ =>
    ⟨_, (aux_sym_3262.val _ _ _).2 ⟨(hc i).2 f ▸ (aux_sym_5923.2 i).2 _ ((aux_sym_3262.val _ _ _).1 h).1, rfl⟩⟩
  choose aux_sym_3308 hd using fun i u k => exists_of_complex_lem_31 m a x hx i _ _ (aux_sym_6589 u k)
  choose k' hk using show ∀ i, ∃ z, Val ⊥ x (aux_sym_4128 a.d κ (π ∘ a.t) i) z by
    rintro (⟨_ | l, u, v⟩ | ⟨p, l⟩)
    exacts [h_step_38665 u v, h_step_9255 l _ (h_step_38665 u v), h_step_9255 l _ ⟨_, h_step_36118 _ _ (P.aux_lem_360 (aux_lem_2269 a hx p))⟩]
  obtain ⟨-, Γ, e, Z, E, z⟩ := aux_decl_209 (I := I) ε (w := fun o => j.map (aux_decl_10 π a.d o)) (w' := Sum.elim (fun _ => v) fun i => of (aux_sym_3308 i)) (by
    rintro ((_ | _) | l) u i
    exacts [P.aux_lem_360 (aux_sym_6589 u i), h_step_36118 _ _ (P.aux_lem_360 (aux_sym_6589 u i)), P.aux_lem_360 (hd l u i)]) hk (fun _ => aux_sym_3836.1) q
  have E' := (aux_sym_121 hc h_step_7060).1 (E.map ψ)
  have aux_sym_1403 : ∀ f : subringSubgroupDef_2 T ⊥ x, ψ f ∈ μ.O (o.pr x) := fun f => ((aux_sym_3262.val _ _ _).1 (aux_sym_7126 f)).1
  have z' : (Z.map (↑)).map ψ * (j.map ψ).submatrix I.β id = 1 :=
    (Matrix.map_mul (f := ψ)).symm.trans ((congrArg (·.map ψ) z).trans (Matrix.map_one _ ψ.map_zero ψ.map_one))
  let Q : aux_sym_6279 μ.M N n := ⟨c.t, fun i => (c.δ i).restrictScalars ℤ, 0, 0, fun i => ((Γ i).map (↑)).map ψ, (j.map ψ).submatrix I.z id, 0⟩
  have aux_sym_7230 := aux_sym_5969 Q (j := j.map ψ) (fun p => congrArg (j.map ψ) (congrFun wi.2.1 p)) fun i u u' h => E'.1 i u u' (wi.1 ▸ h)
  have aux_sym_6384 : (of fun i => Q.aux_sym_3864 (w i) (b i)) = (j.map ψ).submatrix I.β id :=
    funext fun i => (congrArg₂ Q.aux_sym_3864 (wi.2.2 i).1 (wi.2.2 i).2).symm.trans (aux_sym_7230 _)
  obtain ⟨X, hX⟩ := aux_sym_3836.2
  refine ⟨Z.map (↑), z, funext fun u => ?_⟩
  have U := aux_sym_6015 D K μ n c N _ π' _ Q ((e.map (↑)).map ψ) ((Z.map (↑)).map ψ) w b iso aux_sym_10648 pl aux_sym_5923
    (fun i => ⟨rfl, (hc i).1 ▸ aux_sym_1850 _ _ (aux_lem_2269 a hx i), fun _ => rfl⟩)
    (fun i p => ⟨⟨((aux_sym_3262.val _ _ _).1 (P.aux_lem_360 (aux_sym_6589 _ _))).1, aux_sym_1850 _ _ (aux_sym_6589 _ _)⟩, fun k => ⟨aux_sym_1403 _, fun γ h σ s => ?_, aux_sym_1403 _, aux_sym_1403 _,
      fun γ h σ s => ?_⟩⟩)
    (by rw [aux_sym_6384]; exact z')
    (P.eq_of_matrix_lem_921 ((congrArg (· * X) (Matrix.ext fun p k => ((aux_sym_3262.val _ _ _).1 (P.aux_lem_360 (aux_sym_6589 (I.z p) k))).2)).trans hX))
    (flat E' z' fun i f => (P.sum_eq_lem_272 (P.pull c (P.det_lem_41 g) pl) c i _).trans
      (Finset.sum_congr rfl fun l _ => congrArg _ (P.eq_of_derivation_complex_lem_20 _ _)))
    ((congrArg (submatrix · I.z id) E'.2.1).trans E'.2.2.1) (aux_sym_197 u) u.2
  · rw [aux_sym_7230] at U
    rw [Matrix.map_mul]
    exact U.symm
  · refine congrFun₂ (aux_lem_18023 σ.toRingHom z' (Matrix.ext fun _ _ => aux_sym_1850 _ _ (aux_sym_6589 _ _) γ h σ s) ?_) p k
    rw [show (j.map ψ).submatrix I.β id * Q.Γ i = _ from (E.map ψ).aux_sym_9676 i]
    exact Matrix.ext fun _ _ => (map_sub σ _ _).trans (congrArg₂ _ (aux_sym_1850 _ _ (aux_sym_6589 _ _) γ h σ s) (aux_sym_1850 _ _ (hd _ _ _) γ h σ s))
  · refine congrFun₂ (aux_lem_18023 σ.toRingHom z' (Matrix.ext fun _ _ => aux_sym_1850 _ _ (aux_sym_6589 _ _) γ h σ s) ?_) p k
    rw [mul_eq_one_comm.1 z']
    exact Matrix.map_one _ (map_zero _) (map_one _)

include H aux_sym_3262 hc pl h_step_7060 in
theorem small (aux_sym_6015 : auxDef_2013) (h0 : aux_sym_67 m R) (aux_sym_9989 : N ≤ R) (gp : aux_sym_11009 ξ ε) (iso : D.AuxNs199 D (o.mat g)) (aux_sym_10648 : aux_sym_7106 D (o.mat g) (o.pr x))
    (aux_sym_5923 : c.aux_sym_8954 (o.pr x)) (hx : a.AuxStruct101 x) (aux_sym_1850 : ∀ f z, Val m.Γ x f z → auxDef_9257 (ψ f)) (pb : aux_sym_5800 g π)
    (aux_sym_2167 : ∀ x a c, Val ⊥ x (π a) c ↔ Val ⊥ (g • x) a c) {p : (m.κ → ℂ) → ℂ} (hp : aux_sym_7951 ℂ R p) (h_step_39042 : ∀ x, T.ev x (m.J a.I) = p (aux_sym_6799 m x))
    (aux_sym_10903 : auxDef_6426 ℂ R (aux_sym_6799 m x)) (r1 : aux_sym_9152 ℂ R (aux_sym_6799 m ξ) (aux_sym_6799 m ξ)) (r2 : aux_sym_9152 ℂ R (aux_sym_6799 m ξ) (aux_sym_6799 m (g • ξ)))
    {Q : aux_sym_6279 (subringSubgroupDef_2 T m.Γ x) N n} (ok : Q.AuxNs149) (re : aux_sym_7961.Real c Q (ψ.comp (subringSubgroupDef_2 T m.Γ x).subtype) (of fun i => c.row (w i) (b i)))
    (hw : ∀ i, (w i).length ≤ 2 ∧ Q.aux_sym_3864 (w i) (b i) = Pi.single i 1) {Y : aux_sym_5046 N (subringSubgroupDef_2 T m.Γ x)}
    (kl : (of fun i => c.row (w i) (b i)) * (aux_sym_9261 D.L μ.M)⁻¹ * (of fun i => c.row (w i) (b i))ᵀ *
      Y.map (ψ.comp (subringSubgroupDef_2 T m.Γ x).subtype) = 1)
    (hj : ∀ u k, ψ (j u k) = aux_decl_156 c (aux_sym_197 u) u.2 (w k) (b k) ∧ aux_sym_9773 R m a (fun _ => True) (j u k))
    (h_step_8223 : aux_sym_9152 ℂ R (aux_sym_6799 m ξ) fun u v => ε (κ u v)) (h_step_38665 : ∀ u v, ∃ z, Val ⊥ x (κ u v) z) (hκ : ∀ u, (π' ∘ c.row (aux_sym_197 u) u.2) ᵥ*
      (aux_decl_38 (o.mat g)).map (algebraMap ℂ μ.M) = ∑ v, ψ (κ u v) • c.row (aux_sym_197 v) v.2) :
    aux_sym_9152 ℂ ((aux_sym_6872 H.g h0.1).aux_sym_326 28) (aux_sym_6799 m ξ) (of fun (u : aux_sym_7815 n) k => ε (Q.aux_sym_3864 (aux_sym_197 u) u.2 k)) := by
  obtain ⟨I, wi⟩ := aux_exists_lem_241 (fun i => (hw i).1) b
  have u0 := fun i => (aux_sym_6872 H.g h0.1).up (Nat.zero_le i)
  have := fun i => H.aux_sym_3597.aux_sym_10768 ((aux_sym_6872 H.g h0.1).aux_sym_8675 i)
  have := aux_decl_457 H h0.1 h0.2.1
  have := aux_decl_457 H h0.1 (a.hn.trans_le h0.2.2.2.1)
  have := aux_decl_457 H h0.1 aux_sym_9989
  have aux_sym_6170 := fun i => aux_decl_242 H h0.1 (Fintype.card (aux_sym_7815 n)) i
  have h_step_48284 : a.AuxStruct101 ξ := one_smul T.G ξ ▸ aux_lem_16066 a gp.1 hx 1
  obtain ⟨r, hr⟩ : ∃ r, r = of fun u : aux_sym_7815 n => Q.aux_sym_3864 (aux_sym_197 u) u.2 := ⟨_, rfl⟩
  have e1 : r.map (ψ.comp (subringSubgroupDef_2 T m.Γ x).subtype) * (of fun i => c.row (w i) (b i)) = of fun u => c.row (aux_sym_197 u) u.2 :=
    hr ▸ funext fun u => P.eq_of_ring_hom_list_lem_2 re _ _
  have e2 : j.map ψ = (of fun u : aux_sym_7815 n => c.row (aux_sym_197 u) u.2) * ((aux_sym_9261 D.L μ.M)⁻¹ * (of fun i => c.row (w i) (b i))ᵀ) :=
    Matrix.ext fun u k => (hj u k).1
  have tr := fun V W => exists_of_matrix_alg_hom_lem (j := j) (V := V) (W := W) (κ := κ) hc pl h_step_7060 wi
  have aux_sym_2567 := fun j v => aux_decl_257 (j := j) (v := v) (ε := ε) aux_sym_3262 hc pl h_step_7060 aux_sym_6015 wi iso aux_sym_10648 aux_sym_5923 hx aux_sym_1850 h_step_38665
  generalize (of fun i => c.row (w i) (b i)) = 𝓔 at *
  have aux_sym_7858 : j.map ψ * Y.map (ψ.comp (subringSubgroupDef_2 T m.Γ x).subtype) = r.map (ψ.comp (subringSubgroupDef_2 T m.Γ x).subtype) := by
    rw [e2, ← e1, Matrix.mul_assoc _ 𝓔, Matrix.mul_assoc, ← Matrix.mul_assoc 𝓔, kl, Matrix.mul_one]
  have aux_sym_755 : j * Y.map (↑) = r.map (↑) := Matrix.map_injective ψ.injective ((Matrix.map_mul (f := ψ)).trans aux_sym_7858)
  replace tr := tr (Y.map (ψ.comp (subringSubgroupDef_2 T m.Γ x).subtype) * 𝓔) ((aux_sym_9261 D.L μ.M)⁻¹ * 𝓔ᵀ) (by rw [← Matrix.mul_assoc, aux_sym_7858, e1])
    (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc 𝓔, mul_eq_one_comm.1 kl]) hκ
  have hC : ∀ v : Matrix (aux_sym_7815 n) (Fin N) ℂ, (∀ u i, Val ⊥ x (j u i) (v u i)) → aux_sym_2428 I v := fun v aux_sym_6589 => by
    have := (ringHomSubgroupComplexDef_5 T m.Γ x).charZero
    obtain ⟨X, hX⟩ := aux_decl_272 ok
    have e : v * Y.map (ringHomSubgroupComplexDef_5 T m.Γ x) = r.map (ringHomSubgroupComplexDef_5 T m.Γ x) := Matrix.ext fun u k => eq_of_complex_lem_459
      (sum_lem_4 _ fun i => of_complex_lem_104 (aux_sym_6589 u i) (P.aux_lem_360 (aux_sym_7126 (Y i k))))
      ((congrArg (Val ⊥ x · _) (congrFun₂ aux_sym_755 u k)).mpr (P.aux_lem_360 (aux_sym_7126 (r u k))))
    have one := Matrix.map_one (n := Fin N) _ (ringHomSubgroupComplexDef_5 T m.Γ x).map_zero (ringHomSubgroupComplexDef_5 T m.Γ x).map_one
    have rβ : r.submatrix I.β id = 1 := funext fun k => by
      rw [hr]
      change Q.aux_sym_3864 (aux_sym_197 (I.β k)) (I.β k).2 = _
      rw [(wi.2.2 k).1, (wi.2.2 k).2, (hw k).2]
      exact funext fun l => (Pi.single_apply k 1 l).trans (if_congr eq_comm rfl rfl)
    have aux_sym_8374 : r.submatrix I.z id = Q.l := by rw [hr, wi.2.1]; rfl
    refine ⟨(isUnit_det_of_right_inverse ((congrArg (submatrix · I.β id) e).trans
      ((congrArg (·.map (ringHomSubgroupComplexDef_5 T m.Γ x)) rβ).trans one))).ne_zero, Y.map (ringHomSubgroupComplexDef_5 T m.Γ x) * X.map (ringHomSubgroupComplexDef_5 T m.Γ x), ?_⟩
    rw [← Matrix.mul_assoc, show v.submatrix I.z id * Y.map (ringHomSubgroupComplexDef_5 T m.Γ x) = Q.l.map (ringHomSubgroupComplexDef_5 T m.Γ x) from (congrArg (submatrix · I.z id) e).trans
      (congrArg (·.map (ringHomSubgroupComplexDef_5 T m.Γ x)) aux_sym_8374), ← Matrix.map_mul, hX]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have aux_sym_638 := aux_decl_224 H h0.1 0 (complex_lem_22 _ (fun b : Fin n => a.I (b.cast a.hn).succ) (a.I 0)) (complex_le_of_card_lem_4 h0.2.1) r2
  rw [← funext fun b => eq_of_complex_lem_459 (gp.2 _) ((aux_sym_2167 _ _ _).2 (P.aux_lem_360 (aux_lem_2269 a (aux_lem_16066 a gp.1 hx g) b)))] at aux_sym_638
  have aux_sym_3555 := fun i => H.aux_sym_3555 T m _ (aux_lem_8788 h0 (u0 i)) ξ ε gp n a
  obtain ⟨j', ⟨v, aux_sym_6589, aux_sym_3836⟩, q, rj⟩ := spec H a (aux_lem_8788 h0 (u0 6)) gp hx pb aux_sym_2167 (fun j => (hp j).imp fun _ h => ⟨AuxNs924.aux_sym_2248 h.1 (u0 _), h.2⟩)
    h_step_39042 (fun j => AuxNs924.aux_sym_8505 (aux_sym_10903 j) (u0 _)) (complex_lem_202 r1 (u0 _)) (complex_lem_202 r2 (u0 _)) (aux_sym_6170 5).le ((Fintype.card_fin N).trans_le (aux_sym_9989.trans (u0 _)))
    (aux_decl_242 H h0.1 (Fintype.card (aux_sym_3063 (aux_sym_7815 n) n)) 5).le (fun u k => (hj u k).2.imp fun _ h => ⟨h.1.trans (u0 _), h.2⟩)
    (k := aux_sym_4128 a.d κ (π ∘ a.t)) (complex_lem_97.2 (by
      rintro (⟨_ | l, u, v⟩ | ⟨p, l⟩)
      exacts [complex_lem_202 (complex_lem_97.1 (complex_lem_97.1 h_step_8223 u) v) (u0 _), complex_lem_202 (aux_sym_3555 5 l _ h_step_48284 (complex_lem_202 (complex_lem_97.1 (complex_lem_97.1 h_step_8223 u) v) (u0 _)))
        ((aux_sym_6872 H.g h0.1).aux_decl_289 5).ge, complex_lem_202 (aux_sym_3555 5 l _ h_step_48284 (complex_lem_97.1 aux_sym_638 p)) ((aux_sym_6872 H.g h0.1).aux_decl_289 5).ge]))
    (aux_sym_4729.K.P.aux_lem_13039 (aux_lem_13191 (aux_sym_10768 ((aux_sym_6872 H.g h0.1).aux_sym_8675 (1 + 1))) I) (aux_sym_624 H h0.1 2 30))
    (aux_sym_4729.K.P.aux_lem_13039 (aux_lem_5449 (aux_sym_10768 ((aux_sym_6872 H.g h0.1).aux_sym_8675 (1 + 1))) I) (aux_sym_624 H h0.1 2 36)) hC
    fun x' w' k' h1 h2 d => (aux_decl_209 ψ (w := fun o => j.map (aux_decl_10 π a.d o)) h1 h2 d fun _ => tr).1
  obtain ⟨Z, z, aux_sym_6595⟩ := aux_sym_2567 j' v aux_sym_6589 aux_sym_3836 q
  have aux_sym_8197 : j' * Z = r.map (↑) := Matrix.map_injective ψ.injective (by
    have := congrArg (· * (aux_sym_9261 D.L μ.M)⁻¹ * 𝓔ᵀ * Y.map (ψ.comp (subringSubgroupDef_2 T m.Γ x).subtype)) (aux_sym_6595.trans e1.symm)
    simp only [Matrix.mul_assoc] at this kl
    rwa [kl, Matrix.mul_one, Matrix.mul_one] at this)
  have := aux_decl_224 H h0.1 (22 + 1) (matrix_complex_lem_11 _ I) (complex_le_of_card_lem_4 h0.2.1) (complex_lem_202 rj (Function.iterate_add_apply F 17 6 R).ge)
  rw [inv_eq_left_inv (A := (j'.map ε).submatrix I.β id) (B := Z.map ε) ((Matrix.map_mul (f := ε)).symm.trans
    ((congrArg (·.map ε) z).trans (Matrix.map_one _ ε.map_zero ε.map_one))), ← Matrix.map_mul, aux_sym_8197, hr] at this
  exact this
end aux_sym_4729.C.J
