import Proofs.Derivation.DerivationMvpolyPolyEq48
import Proofs.MvPolynomial.MvpolyPolyMatrix172

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.aux_sym_1455
open Matrix aux_sym_4504 aux_sym_4504.K aux_sym_4504.A aux_sym_4504.aux_sym_6424 AuxStruct54
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 auxDef_12172 aux_sym_3127 AuxNs2220)

theorem ring_hom_eq_lem_14 {n : ℕ} {R R' A : Type} [CommRing R] [CommRing R'] [CommRing A] {x : R →+* A} {x' : R' →+* A} {φ φ' σ} {G G'} {Γ : aux_sym_5046 n A}
    (h : x.comp φ = RingHom.comp σ x) (h' : x'.comp φ' = σ.comp x') (c : AuxNs4985 σ (G.map x) (G'.map x') Γ) (j : ℕ) :
    (aux_decl_495 φ' G' j).map x' * Γ = Γ.map (σ ^ j : A →+* A) * (aux_decl_495 φ G j).map x := by
  induction j with
  | zero => simp [aux_decl_495, aux_sym_341]
  | succ j ih =>
    have u : ∀ g : aux_sym_5046 n R, (g.map φ).map x = (g.map x).map σ := fun g => Matrix.ext fun i j => RingHom.congr_fun h _
    have u' : ∀ g : aux_sym_5046 n R', (g.map φ').map x' = (g.map x').map σ := fun g => Matrix.ext fun i j => RingHom.congr_fun h' _
    rw [aux_decl_495, aux_decl_495, Matrix.map_mul, Matrix.map_mul, u, u', mul_assoc, c, ← mul_assoc, ← Matrix.map_mul, ih, Matrix.map_mul, mul_assoc, pow_succ']
    rfl
variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {L N d k : ℕ} {α β : aux_sym_5046 D.n ℚ} {y y' : aux_sym_3583 D.n ℝ} {E E' : AuxStruct153 e}
  {κ κ' : aux_sym_5046 D.n (aux_sym_1633 p)}
theorem aux_lem_12350 (h : aux_sym_10430 D D (d * p ^ k) α) (c : d.Coprime p) (u : ∀ q, aux_sym_2031 q 1 (aux_sym_4055 p α)) (u' : ∀ q, aux_sym_2031 q 1 (aux_sym_4055 p α⁻¹)) : aux_sym_10430 D D (p ^ k) α := by
  have t : ∀ α : aux_sym_5046 D.n ℚ, (∃ A, aux_sym_7836.aux_sym_3395 A = ((d * p ^ k : ℕ) : ℚ) • α) → (∀ q, aux_sym_2031 q 1 (aux_sym_4055 p α)) → ∃ A, aux_sym_7836.aux_sym_3395 A = ((p ^ k : ℕ) : ℚ) • α :=
    fun α ⟨A, e⟩ i => aux_sym_10118.1 fun a b => Nat.eq_one_iff_not_exists_prime_dvd.2 fun l pl ld => by
    by_cases z : l = p
    · have e' : (p ^ k : ℕ) * α a b = Rat.divInt (A a b) d := by
        rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast (Nat.pos_of_mul_pos_left (aux_lem_24013 c)).ne'), mul_comm, ← mul_assoc]
        exact_mod_cast (congrFun₂ e a b).symm
      exact pl.ne_one (Nat.eq_one_of_dvd_coprimes c (ld.trans (Int.natCast_dvd_natCast.1 (e' ▸ Rat.den_dvd _ _))) (z ▸ dvd_rfl))
    · refine of_norm_lem_18 (q := ⟨⟨l, pl⟩, z⟩) ?_ ld
      rw [Rat.cast_mul, norm_mul, Rat.cast_natCast]
      exact mul_le_one₀ (aux_sym_10707 _ _) (norm_nonneg _) (i _ a b)
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := aux_iff_lem_2089.1 h
  exact aux_iff_lem_2089.2 ⟨pow_pos aux_decl_168.pos k, h1, h2, h3, t _ h4 u, t _ h5 u'⟩
theorem aux_sym_4537 {a : e.w.V} (h : IsUnit a) : 1 ≤ e.v.ν a.1 := by
  obtain ⟨u, h⟩ := h.exists_right_inv
  have := congrArg (fun z : e.w.V => e.v.ν z.1) h
  simp only [MulMemClass.coe_mul, map_mul, OneMemClass.coe_one, map_one] at this
  exact this ▸ mul_le_of_le_one_right (e.v.ν.nonneg _) ((e.aux_sym_3482 _).1 u.2)
theorem aux_sym_8228 {a : aux_sym_9729 e L} {ξ} (h : a.aux_sym_7508 ξ y E) (h' : a.aux_sym_7508 ξ y' E') : ∃ γ ∈ D.aux_sym_5807 L, E' * aux_decl_38 (aux_sym_5088 γ) = E :=
  let ⟨γ, g, _, u⟩ := ((a.fr _ _ _ h).2.2 _ _).1 h'; ⟨γ, g, complex_eq_lem_569 γ ▸ u⟩
theorem aux_sym_4074 {A : Type} [CommRing A] (G : aux_sym_5046 e.s.N A) : aux_decl_814 e.H e.μ G = (of fun i j : {c // e.s.w c = 2} => G i.1 j.1).det :=
  det_submatrix_equiv_self (Equiv.subtypeEquivRight fun i => by
    have := e.hH.2.2 i
    rw [Fin.ext_iff]
    show _ ↔ _ = 2
    omega) (of fun i j : {c // e.s.w c = 2} => G i.1 j.1)
theorem aux_sym_5881 (N : ℕ) : aux_sym_4055 p (e.δ ^ N) ∈ aux_sym_8795 D p 3 := by
  induction N with
  | zero => rw [pow_zero, aux_eq_lem_7028]; exact aux_mem_lem_2615
  | succ N u => rw [pow_succ, aux_eq_lem_7517]; exact aux_lem_15787 u (e.aux_sym_9828.aux_sym_7902.1.elim fun _ h => aux_mem_lem_856 h e.aux_sym_9828.aux_sym_7902.2.2.1)
theorem aux_eq_lem_6328 (N : ℕ) : aux_sym_79 (e.δ ^ N) D.y₀ = D.y₀ := by
  induction N with
  | zero => exact aux_lem_7875 _
  | succ N u => rw [pow_succ, aux_lem_12298, aux_lem_19745 e.aux_sym_9828.aux_sym_7902.2.1, u]
variable (e) in
abbrev aux_decl_329 : e.W →+* ℂ := e.w.V.subtype.comp e.ι
theorem aux_eq_lem_15564 (n : ℕ) (w) : aux_decl_329 e ((e.ringHomDef_149 ^ n) w) = (e.v.σ.toRingHom ^ n) (aux_decl_329 e w) :=
  RingHom.congr_fun (aux_lem_18339 (x := aux_decl_329 e) (φ := e.ringHomDef_149) (σ := e.v.σ.toRingHom) (RingHom.ext fun w => e.hK.1 w.1) n) w
section
variable {a a' : aux_sym_9729 e L} {ξ aux_sym_444 Γ}
theorem eq_of_complex_lem_518 (aux_sym_6833 : aux_sym_6671.E.AuxStruct65 D) (o : a.aux_sym_7508 ξ y E) (h : (p : ℂ) ^ k • (E * aux_decl_38 α) = (p : ℂ) ^ k • (E * aux_decl_38 β)) : α = β := by
  refine sub_eq_zero.1 (Matrix.ext fun i j => congrFun (aux_sym_6833 (fun i => (α - β) i j) fun y' m => funext fun r => ?_) i)
  have := ((a.fr _ _ _ o).2.1.2.2.1 (aux_sym_135 (aux_sym_8218 fun i => (α - β) i j))).1 (funext fun r => by
    simpa [mulVec, dotProduct, mul_apply, aux_sym_135, aux_sym_8218, mul_sub, sub_eq_zero] using congrFun₂ (smul_right_injective _ (aux_decl_421 (K := ℂ) (p := p) k) h) r j) y' m
  rw [aux_sym_905, aux_sym_6671.L.complex_eq_lem_106] at this
  exact Complex.ofReal_eq_zero.1 ((Complex.ofRealHom.map_mulVec _ _ r).trans (congrFun this r))
theorem aux_decl_137 (aux_sym_6833 : aux_sym_6671.E.AuxStruct65 D) (t : AuxNs2322 e N a a' κ α y ξ aux_sym_444 Γ) (t' : AuxNs2322 e N a a' κ' β y' ξ aux_sym_444 Γ) (o : auxDef_12172 e.w D β) : auxDef_12172 e.w D α := by
  obtain ⟨-, -, E, E', u, u', t⟩ := t
  obtain ⟨h, -, F, F', v, v', t'⟩ := t'
  obtain ⟨γ, g, rfl⟩ := aux_sym_8228 u v
  obtain ⟨γ', g', rfl⟩ := aux_sym_8228 v' u'
  rw [eq_of_complex_lem_518 (α := α) (β := aux_sym_5088 γ' * β * aux_sym_5088 γ) (k := 2 * N) aux_sym_6833 u' (by
    rw [t, ← Matrix.mul_assoc, ← t', aux_eq_lem_12289, aux_eq_lem_12289, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc])]
  exact aux_lem_21280 (aux_lem_11085 g) (aux_lem_21280 h (aux_lem_23255 ⟨1, Nat.coprime_one_left p, aux_lem_11085 g'⟩) o) (aux_lem_23255 ⟨1, Nat.coprime_one_left p, aux_lem_11085 g⟩)
variable (aux_sym_7314 : auxDef_6781) {φ : a.R →+* a.R} (l : AuxNs6498.Lift a φ) {x : a.R →+* e.W}
include aux_sym_7314 l
theorem aux_lem_2095 (K : aux_sym_10933.AuxStruct224 p e.H e.μ ⊤) (m : a ∈ e.𝒜 L) (f : AuxNs6498.AuxNs6441 (e.Φ a φ)) (h : ∀ G, AuxNs3051 e a e.ringHomDef_149 x G → AuxNs6441 e.H e.μ G) :
    x.comp φ = e.ringHomDef_149.comp x ∧ AuxNs3051 e a e.ringHomDef_149 x ((e.Φ a φ).map x) := by
  obtain ⟨-, P, -, h_step_27737, -⟩ := aux_sym_7314.2 p e.toLoc
  have o := aux_sym_10933.aux_lem_7800 e m l
  have d := aux_sym_10933.ideal_of_prime_lem_6 K.hp.1 K.hp.2 P
  have q := aux_sym_10933.ideal_of_ring_hom_lem_4 (x := x) l h_step_27737
  obtain ⟨⟨Y, t, -⟩, -⟩ := K.ty _ _ _ o _ _ _ _ _ d q
  obtain ⟨g, aux_sym_4870, eg⟩ := o.wn
  have r := K.aux_sym_2534 o d q t (of_det_lem_7 (aux_decl_667 (aux_decl_311.1 f) x) (by
    rw [show e.Φ a φ = _ from eg, Matrix.map_mul, eq_of_ring_hom_lem_222, det_mul, aux_sym_2935, det_diagonal]
    exact (IsRegular.prod fun _ _ => P.1.pow _).mul (det_lem_27 (of_ring_hom_lem_48 aux_sym_4870 x)).isRegular) (h _ ⟨φ, l, Y, t, rfl⟩))
  exact ⟨r, φ, l, 1, r ▸ K.aux_sym_62 o d _, (one_mul _).symm⟩
theorem aux_lem_32468 (h : x.comp φ = e.ringHomDef_149.comp x) : ∃ n, 0 < n ∧ ∀ r, (e.ringHomDef_149 ^ n) (x r) = x r := by
  obtain ⟨-, P, -, -, aux_sym_8152, -⟩ := aux_sym_7314.2 p e.toLoc
  obtain ⟨f, aux_sym_4369, -⟩ := a.aux_sym_4369
  obtain ⟨n, n0, u⟩ := aux_sym_8806 _ (aux_sym_6695 p e.W) f aux_sym_4369 x (aux_sym_6522.aux_le_lem x) e.ringHomDef_149 (aux_sym_6522.aux_le_lem _) fun w => by
    obtain ⟨b, hb, l⟩ := (e.hK.2 w.1.1).1 w.1.2 1 one_pos
    obtain ⟨n, n0, hn⟩ := lt_of_ring_hom_subfield_lem e.v.σ.toRingHom aux_decl_168 hb
    have ν : ∀ n c, e.v.ν ((e.v.σ.toRingHom ^ n) c) = e.v.ν c := fun n => by
      induction n with
      | zero => exact fun _ => rfl
      | succ n u => exact fun c => pow_succ e.v.σ.toRingHom n ▸ (u _).trans (e.v.fr c).1
    refine ⟨n, n0, by_contra fun k => (aux_sym_4537 ((aux_lem_4324 P (aux_sym_8840 aux_sym_7314 _).2.2.1 (mt Ideal.mem_span_singleton.2 k)).map e.ι)).not_gt ?_⟩
    show e.v.ν (aux_decl_329 e _) < 1
    rw [map_sub, aux_eq_lem_15564, ← sub_add_sub_cancel _ b]
    nth_rw 1 [← hn]
    exact (e.v.aux_sym_2268 _ _).trans_lt (max_lt (by rwa [← map_sub, ν]) (by rwa [e.v.ν.map_sub]))
  have := P.2
  exact ⟨n, n0, RingHom.congr_fun (aux_sym_2534 aux_decl_168 aux_sym_8152 l (x := (e.ringHomDef_149 ^ n).comp x) (by
    rw [RingHom.comp_assoc, h, ← RingHom.comp_assoc, ← RingHom.comp_assoc, ← RingHom.mul_def, ← RingHom.mul_def, pow_mul_comm']) h
    fun r => Ideal.mem_span_singleton.1 (u r))⟩
end
variable {a a' : aux_sym_9729 e 3} {φ : a.R →+* a.R} (h3 : 3 < p) (hδ : aux_sym_10430 D D p e.δ ∧ auxDef_12172 e.w D e.δ) (m : a ∈ e.𝒜 3) (l : AuxNs6498.Lift a φ)
  (f : AuxNs6498.AuxNs6441 (e.Φ a φ))
include h3 hδ m l f
theorem aux_decl_214 (o : Prop) (c : d.Coprime p) (N : ℕ) : ∀ x β E, (o → aux_sym_10430 D D d β) → a.aux_sym_7508 x (aux_sym_79 β D.y₀) E → ∃ α β' E', aux_sym_10430 D D (p ^ N) α ∧
    aux_sym_4055 p α ∈ aux_sym_8795 D p 3 ∧ (o → aux_sym_10430 D D d β') ∧ α * β = β' * e.δ ^ N ∧ a.aux_sym_7508 (x.comp (φ ^ N)) (aux_sym_79 α (aux_sym_79 β D.y₀)) E' ∧
    (p : ℂ) ^ N • (E' * aux_decl_38 α) = ((aux_decl_495 φ (e.Φ a φ) N).map x).map e.w.V.subtype * E := by
  induction N with
  | zero => exact fun x β E h u => ⟨1, β, E, aux_lem_5485, pow_zero e.δ ▸ aux_sym_5881 0, h, by simp, by rwa [aux_lem_7875], by
      rw [aux_decl_495, aux_sym_341, aux_sym_341, aux_eq_lem_8533, pow_zero, one_smul, Matrix.mul_one, Matrix.one_mul]⟩
  | succ N ih =>
    intro x β E h u
    obtain ⟨γ, g, β₁, h₁, r, F, F', v, v', w⟩ : ∃ γ ∈ D.aux_sym_5807 3, ∃ β', (o → aux_sym_10430 D D d β') ∧ e.δ * aux_sym_5088 γ * β = β' * e.δ ∧
        AuxNs6498.aux_sym_6738 a a p φ (e.Φ a φ) (e.δ * aux_sym_5088 γ) x (aux_sym_79 β D.y₀) := by
      by_cases n : o
      · obtain ⟨γ, g, β', k⟩ := e.fld_1150.aux_sym_8267 a m φ d β x E l f c (h n) u
        exact ⟨γ, g, β', fun _ => k.1, k.2⟩
      · obtain ⟨γ, g, -, k⟩ := e.fld_1150.ord a m φ l f x _ E u
        exact ⟨γ, g, e.δ * aux_sym_5088 γ * β * e.δ⁻¹, fun z => (n z).elim, by rw [mul_assoc _ _ e.δ, aux_eq_lem_14076 hδ.1, mul_one], k⟩
    obtain rfl := aux_sym_9219 h3 dvd_rfl v u
    have t : aux_sym_79 (e.δ * aux_sym_5088 γ) (aux_sym_79 β D.y₀) = aux_sym_79 β₁ D.y₀ := by rw [← aux_lem_12298, r, aux_lem_12298, aux_lem_19745 e.aux_sym_9828.aux_sym_7902.2.1]
    obtain ⟨α, β', E', a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912⟩ := ih _ β₁ F' h₁ (t ▸ v')
    refine ⟨α * (e.δ * aux_sym_5088 γ), β', E', by simpa only [pow_succ, mul_one] using aux_lem_5129 a1 (aux_lem_5129 hδ.1 (aux_lem_11085 g)), by
      rw [aux_eq_lem_7517, aux_eq_lem_7517]; exact aux_lem_15787 a2 (aux_lem_15787 (pow_one e.δ ▸ aux_sym_5881 1) (aux_mem_lem_1566 h3 (aux_mem_lem_2415 g))), a3,
      by rw [mul_assoc, r, ← mul_assoc, aux_sym_6438, mul_assoc, pow_succ], by rwa [aux_lem_12298, t, pow_succ'], ?_⟩
    rw [aux_eq_lem_12289, pow_succ', mul_smul, ← Matrix.mul_assoc, ← Matrix.smul_mul, aux_sym_1912, Matrix.mul_assoc, ← Matrix.mul_smul, w, aux_decl_495,
      Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc]
    rfl
omit h3 hδ m l f in
theorem eq_of_ring_hom_lem_149 (G : aux_sym_5046 e.s.N a.R) {ξ} {aux_sym_444 : a'.R →+* e.w.V} {Γ} : (G.map fun r => .X (.inl r)).map (aux_sym_8066 e.ι ξ aux_sym_444 Γ) = G.map ξ :=
  Matrix.ext fun _ _ => aux_eq_lem_2534 ..
theorem aux_sym_3960 {ξ aux_sym_444 Γ} (g : normDef_41 3 κ (aux_sym_4055 p 1)) (o : aux_decl_482 e N α y) (t : AuxNs2322 e N a a' κ α y ξ aux_sym_444 Γ) : aux_sym_10258 k (AuxNs2220 e.w D 3 N False 1) MvPolynomial.C
    (fun r => .X (.inl ((φ ^ N) r))) (fun r => .X (.inr (.inl r))) ((p : aux_sym_4504.AuxNs297 e a a') ^ N • (aux_decl_495 φ (e.Φ a φ) N).map fun r => .X (.inl r))
    ((p : aux_sym_4504.AuxNs297 e a a') ^ k • aux_sym_8907 a a') (aux_sym_8066 e.ι ξ aux_sym_444 Γ) := by
  obtain ⟨d, β, β', τ, -, cd, b, b', rfl, -, hτ, -, -, r⟩ := o
  obtain ⟨t1, t2, E, E', o, o', t⟩ := t
  obtain ⟨α₁, β₁, F, a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912⟩ := aux_decl_214 h3 hδ m l f True cd N ξ β E (fun _ => b) o
  have hk := aux_lem_5129 (aux_lem_5129 b' hτ) (aux_lem_33225 (a3 trivial))
  have q : β' * τ * β₁⁻¹ * α₁ = α := by
    rw [← mul_one α, ← mul_one α₁, ← aux_eq_lem_8832 b, ← mul_assoc α, ← mul_assoc α₁, r, aux_sym_6438, mul_assoc β₁, mul_assoc _ β₁⁻¹, ← mul_assoc β₁⁻¹,
      aux_eq_lem_14076 (a3 trivial), one_mul, ← mul_assoc, ← mul_assoc]
  generalize β' * τ * β₁⁻¹ = θ at q hk
  subst q
  have aux_sym_5702 := aux_mem_lem_856 t1 (aux_lem_19064 three_pos (aux_lem_30736 t2 g))
  rw [aux_eq_lem_7517] at aux_sym_5702
  replace aux_sym_5702 := aux_mem_lem_1592 h3 a2 aux_sym_5702
  have aux_sym_5736 := aux_lem_17792 h3 aux_sym_5702
  rw [aux_eq_lem_13502 hk] at aux_sym_5736
  rw [mul_right_comm] at hk
  have u := aux_sym_9398 aux_sym_6135 a1 aux_sym_1912
  rw [aux_lem_12298] at o'
  rw [two_mul, pow_add, aux_eq_lem_12289, ← Matrix.mul_assoc] at t
  have w := (smul_mul_smul_comm ((p : ℂ) ^ k / p ^ N) _ ((p : ℂ) ^ N) _).trans
    (congrArg₂ (· • ·) (div_mul_cancel₀ _ (aux_decl_421 N)) (nonsing_inv_mul_cancel_right _ (Γ.map e.w.V.subtype) u))
  refine ⟨aux_eq_lem_14523 .., θ, ⟨aux_lem_12350 hk (cd.mul_left cd) (fun _ => aux_lem_12701 aux_sym_5702) fun _ => aux_lem_12701 aux_sym_5736, aux_lem_19064 three_pos ?_, False.elim⟩,
    ξ.comp (φ ^ N), aux_sym_444, _, F, E', _, funext fun r => (aux_eq_lem_2534 e.ι ξ aux_sym_444 Γ _).symm, funext fun r => (aux_eq_lem_953 e.ι ξ aux_sym_444 Γ r).symm, aux_sym_6135, o',
    (aux_sym_7377 (aux_decl_421 N) (aux_decl_421 k) (aux_eq_lem_4216 a1) aux_sym_1912 w).2 t, ?_⟩
  · rw [aux_eq_lem_7028]; exact aux_sym_5702.2.1
  · rw [aux_decl_78, aux_decl_78, aux_decl_78, aux_decl_78, aux_eq_lem_11895, eq_of_ring_hom_lem_149, w]
variable (aux_sym_6833 : aux_sym_6671.E.AuxStruct65 D) (m' : a' ∈ e.𝒜 3)
include aux_sym_6833 m'
theorem aux_decl_48 {ξ aux_sym_444 Γ} (g : normDef_41 3 κ (aux_sym_4055 p 1)) (t : AuxNs2322 e N a a' κ α (aux_sym_79 1 D.y₀) ξ aux_sym_444 Γ) (h : ∀ f, (∀ α y ζ ζ' Γ', aux_decl_482 e N α y →
    AuxNs2322 e N a a' κ α y ζ ζ' Γ' → val e a a' e.ι ζ ζ' Γ' f = 0) → val e a a' e.ι ξ aux_sym_444 Γ f = 0) : aux_sym_10430 D D (p ^ N) (α * (e.δ ^ N)⁻¹) := by
  have c1 := Nat.coprime_one_left p
  obtain ⟨B, _, ι, ι', ω, ζ, k, c, T⟩ : ∃ (B : Type) (_ : CommRing B), ∃ ι ι' ω ζ k c, aux_sym_3127 a a' (AuxNs2220 e.w D 3 N False 1) B ι ι' ω ζ k c :=
    e.fld_1150.tg 1 c1 a m a' m' N False 1
  obtain ⟨-, β, u, x, x', y, F, F', c', h1, h2, o, o', aux_sym_5336, aux_sym_5555⟩ := of_ring_hom_lem_86 T (aux_sym_8066 e.ι ξ aux_sym_444 Γ) (aux_eq_lem_14523 e.ι ξ aux_sym_444 Γ) fun f' u =>
    h f' fun α y ξ aux_sym_444 Γ o t => u _ (aux_sym_3960 h3 hδ m l f g o t)
  obtain rfl : x = ξ.comp (φ ^ N) := RingHom.ext fun r => (congrFun h1 r).trans (aux_eq_lem_2534 ..)
  obtain rfl : x' = aux_sym_444 := RingHom.ext fun r => (congrFun h2 r).trans (aux_eq_lem_953 ..)
  obtain ⟨-, -, E, E', v, v', t⟩ := t
  obtain ⟨α₁, β₁, F₁, a1, -, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912⟩ := aux_decl_214 h3 hδ m l f True c1 N ξ 1 E (fun _ => aux_lem_5485) v
  obtain ⟨γ, g, rfl⟩ := aux_sym_8228 aux_sym_6135 o
  obtain ⟨γ', g', rfl⟩ := aux_sym_8228 o' v'
  rw [aux_decl_78, aux_decl_78, aux_decl_78, aux_decl_78, aux_eq_lem_11895, eq_of_ring_hom_lem_149] at aux_sym_5555
  have := (aux_sym_7377 (F := E' * aux_decl_38 (aux_sym_5088 γ' * β * aux_sym_5088 γ)) (aux_decl_421 N) (aux_decl_421 k) (aux_eq_lem_4216 a1) aux_sym_1912 aux_sym_5555).1 (by
    rw [← Matrix.mul_assoc c', ← aux_sym_5336, aux_eq_lem_12289, aux_eq_lem_12289, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc])
  rw [← pow_add, ← two_mul, ← t, Matrix.mul_assoc, ← aux_eq_lem_12289] at this
  rw [← eq_of_complex_lem_518 aux_sym_6833 v' this, ← mul_one α₁, aux_sym_6438, ← mul_assoc, mul_assoc _ (e.δ ^ N), aux_eq_lem_8832 (aux_lem_9974 hδ.1 hδ.2 N).1, mul_one]
  simpa only [one_mul, mul_one] using aux_lem_5129 (aux_lem_5129 (aux_lem_5129 (aux_lem_11085 g') u.1) (aux_lem_11085 g)) (a3 trivial)
theorem aux_sym_8244 (aux_sym_7314 : auxDef_6781) {φ'} (l' : AuxNs6498.Lift a' φ') (f' : AuxNs6498.AuxNs6441 (e.Φ a' φ')) {x : a.R →+* e.W} {x' : a'.R →+* e.W} {Γ : aux_sym_4702 e}
    (t : AuxNs2322 e N a a' κ α (aux_sym_79 1 D.y₀) (e.ι.comp x) (e.ι.comp x') (Γ.map e.ι)) (h : x.comp φ = e.ringHomDef_149.comp x) (h' : x'.comp φ' = e.ringHomDef_149.comp x')
    (c : AuxNs4985 e.ringHomDef_149 ((e.Φ a φ).map x) ((e.Φ a' φ').map x') Γ) : ∃ j, 0 < j ∧ aux_sym_10430 D D (p ^ j) (α * e.δ ^ j * α⁻¹) := by
  have c1 := Nat.coprime_one_left p
  obtain ⟨n, n0, hn⟩ := aux_lem_32468 aux_sym_7314 l h
  have hc : AuxNs14 e N a a' κ (aux_decl_329 e) ((aux_decl_329 e).comp x) ((aux_decl_329 e).comp x') (Γ.map (aux_decl_329 e)) := fun f u =>
    (aux_eq_lem_13763 e.w.V.subtype e.ι (e.ι.comp x) (e.ι.comp x') (Γ.map e.ι) f).symm.trans (congrArg Subtype.val (u _ _ _ _ _ t))
  have al : ∀ i j, IsAlgebraic ((aux_decl_329 e).comp x).range (aux_decl_329 e (Γ i j)) := (aux_sym_299 (M := 1) c1 m m' ℂ _ _ _ _ hc).2.1
  obtain ⟨j, aux_sym_3336, hj⟩ := aux_lt_lem_1047 (fun (s : Bool ⊕ _ × _) j => ∀ w ∈ s.elim (cond · (Set.range x) (Set.range x')) fun i => {Γ i.1 i.2},
      (e.ringHomDef_149 ^ j) w = w) (Sum.rec (Bool.rec ((aux_lem_32468 aux_sym_7314 l' h').imp fun _ u => ⟨u.1, Set.forall_mem_range.2 u.2⟩)
      ⟨n, n0, Set.forall_mem_range.2 hn⟩) fun i => by
    obtain ⟨s, s0, u⟩ := aux_sym_745 (e.v.σ.toRingHom ^ n) (RingHom.injective _) Subtype.val_injective (RingHom.ext fun ⟨_, r, z⟩ => by
      subst z
      exact (aux_eq_lem_15564 n (x r)).symm.trans (congrArg (aux_decl_329 e) (hn r))) (al i.1 i.2)
    exact ⟨n * s, Nat.mul_pos n0 s0, fun _ z => z ▸ aux_injective_lem_273 e.toLoc (Subtype.ext ((aux_eq_lem_15564 _ _).trans (pow_mul e.v.σ.toRingHom n s ▸ u)))⟩)
    fun _ b c u v w z => by rw [pow_add, RingHom.mul_def, RingHom.comp_apply, v w z, u w z]
  have i := congrArg (aux_decl_329 e).mapMatrix (ring_hom_eq_lem_14 h h' c j)
  rw [show Γ.map (e.ringHomDef_149 ^ j : _ →+* _) = Γ from Matrix.ext fun r s => hj (.inr (r, s)) _ rfl, map_mul, map_mul] at i
  obtain ⟨hα, -, E, E', v, v', t⟩ := t
  obtain ⟨α₁, β₁, F, -, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912⟩ := aux_decl_214 h3 hδ m l f True c1 j _ 1 E (fun _ => aux_lem_5485) v
  obtain ⟨α₂, -, F', aux_sym_8407, -, -, -, aux_sym_7089, aux_sym_4226⟩ := aux_decl_214 h3 hδ m' l' f' False c1 j _ α E' False.elim (aux_lem_7875 D.y₀ ▸ v')
  rw [RingHom.comp_assoc, aux_lem_18339 h, show RingHom.comp _ x = x from RingHom.ext fun r => hj (.inl true) _ ⟨r, rfl⟩] at aux_sym_6135
  rw [RingHom.comp_assoc, aux_lem_18339 h', show RingHom.comp _ x' = x' from RingHom.ext fun r => hj (.inl false) _ ⟨r, rfl⟩] at aux_sym_7089
  rw [mul_one] at aux_sym_6438
  subst aux_sym_6438
  obtain ⟨γ, g, rfl⟩ := aux_lem_24660 (a3 trivial) c1 three_pos (aux_sym_10146 h3) (aux_mem_lem_1592 h3 (aux_sym_5881 j) (aux_eq_lem_7517 (p := p) β₁ _ ▸ a2))
  rw [aux_lem_7875, aux_lem_12298, aux_eq_lem_6328, aux_eq_lem_2869] at aux_sym_6135
  rw [aux_eq_lem_12289, ← Matrix.mul_assoc, aux_sym_9219 h3 dvd_rfl (aux_lem_19496 g aux_sym_6135) (aux_lem_7875 D.y₀ ▸ v)] at aux_sym_1912
  obtain ⟨γ', g', rfl⟩ := aux_sym_8228 aux_sym_7089 v'
  refine ⟨j, aux_sym_3336, ?_⟩
  rw [eq_of_complex_lem_518 (α := α * e.δ ^ j) (β := aux_sym_5088 γ' * α₂ * α) (k := j + 2 * N) aux_sym_6833 v' ?_, mul_assoc, aux_eq_lem_8832 hα, mul_one]
  · simpa only [one_mul] using aux_lem_5129 (aux_lem_11085 g') aux_sym_8407
  rw [pow_add, mul_smul, mul_smul, aux_eq_lem_12289, aux_eq_lem_12289, aux_eq_lem_12289, ← Matrix.mul_assoc, ← Matrix.smul_mul, t, Matrix.mul_assoc, ← Matrix.mul_smul, aux_sym_1912,
    smul_comm, ← Matrix.mul_assoc E', ← Matrix.mul_assoc E', ← Matrix.smul_mul, aux_sym_4226, Matrix.mul_assoc, ← Matrix.mul_smul, t,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact congrArg (· * E) i.symm
omit h3 hδ m l f aux_sym_6833 m' in
theorem aux_sym_5325 (aux_sym_7314 : auxDef_6781) (ty : aux_sym_1345) (nat : auxDef_9725) (aux_sym_7426 : AuxNs2885) (aux_sym_8571 : auxDef_13442) (aux_sym_638 : aux_sym_8605) (aux_sym_2827 : ringHomDef_107) (aux_sym_1110 : auxDef_768) : auxDef_9884 := fun D 𝒞 g s => by
  obtain ⟨c1, _, aux_sym_638⟩ := aux_sym_638 D 𝒞 g s
  obtain ⟨c2, -, aux_sym_2827⟩ := aux_sym_2827 D 𝒞 g s
  obtain ⟨aux_sym_10146, -, aux_sym_1110⟩ := aux_sym_1110 D 𝒞 g s
  obtain ⟨aux_sym_10046, -, K⟩ := toE (toP (aux_sym_10933.aux_decl_203 ty nat aux_sym_7426)) D 𝒞 g s
  refine ⟨c1 + c2 + aux_sym_10146 + aux_sym_10046, by omega, fun p _ e u l N α aux_sym_1573 => ?_⟩
  have c := Nat.coprime_one_left p
  have one : AuxStruct26 D p 1 := ⟨1, c, aux_lem_5485⟩
  replace K : aux_sym_10933.AuxStruct224 p e.H e.μ ⊤ := K p e u (by omega)
  obtain ⟨E₀, ⟨F, -, -, aux_sym_4369, -⟩, aux_sym_638⟩ := aux_sym_638 p e u (by omega)
  replace aux_sym_2827 := aux_sym_2827 p e u (by omega) 1 c
  obtain ⟨ev, _, -, _, -, _, -, _, _, _, _, -, _, -, hα, -, _, _, o₁, h_step_25023, -⟩ := id aux_sym_1573
  replace aux_sym_1110 := aux_sym_1110 p e u (by omega) N α D.y₀ 1 1 α aux_sym_1573 one one (by simp) hα 1 c
  have aux_sym_6833 := (aux_sym_8571 D _ s e.aux_sym_7269).1
  obtain ⟨-, P, -, h_step_27737, -⟩ := aux_sym_7314.2 p e.toLoc
  obtain ⟨a₀, m₀, x₀, F₀, u₀⟩ := e.fld_1150.cover 1 (aux_sym_79 1 D.y₀) c (by rw [aux_lem_7875]; exact aux_lem_8419 o₁)
  obtain ⟨φ₀, l₀⟩ := aux_sym_10933.aux_exists_lem_184 e m₀
  obtain ⟨a, m, -, -, ξ, φ, -, ⟨E, o⟩, -, l, f⟩ := e.fld_1150.can _ a₀ m₀ φ₀ x₀ _ F₀ l₀ u₀ (e.fld_1150.hs _ a₀ m₀ φ₀ 1 1 x₀ F₀ l₀ c aux_lem_5485 u₀)
  obtain ⟨a₁, m₁, x₁, F₁, u₁⟩ := e.fld_1150.cover 1 (aux_sym_79 α (aux_sym_79 1 D.y₀)) c (by rw [aux_lem_7875]; exact aux_lem_8419 h_step_25023)
  obtain ⟨φ₁, l₁⟩ := aux_sym_10933.aux_exists_lem_184 e m₁
  obtain ⟨U, x, x', Γ, fa, z, -, -, rfl, -⟩ := aux_sym_1110 a m a₁ m₁ ξ x₁ E F₁ o u₁
  obtain ⟨a', m', -, -, aux_sym_444, φ', -, ⟨E', o'⟩, -, l', f'⟩ := e.fld_1150.can _ a₁ m₁ φ₁ _ _ F₁ l₁ u₁ (by
    rw [← aux_sym_4074, RingHom.comp_apply, ← eq_of_ring_hom_lem_158]
    exact ((aux_sym_2827 a m a₁ m₁ N _ U x x' Γ fa).2.2.2.1 φ₁ l₁).map _)
  obtain ⟨U, x, x', Γ, fa, z, aux_sym_9445, rfl, rfl, t⟩ := aux_sym_1110 a m a' m' ξ aux_sym_444 E E' o o'
  obtain ⟨aux_sym_6886, h_step_43865, cm, -, off, -⟩ := aux_sym_2827 a m a' m' N _ U x x' Γ fa
  have aux_sym_5621 : (e.ι.comp z).comp U.j = e.ι := congrArg e.ι.comp aux_sym_9445
  obtain ⟨_, _, v, t'⟩ := off _ aux_sym_5621
  obtain ⟨w, ε, k, h_step_49238, h_step_35845, -, h_step_31865⟩ := aux_sym_638 1 c a m 1 _ E one o
  obtain rfl : z.comp x = w := RingHom.ext fun r => aux_injective_lem_273 e.toLoc (RingHom.congr_fun k r)
  obtain ⟨h, b⟩ := aux_lem_2095 aux_sym_7314 l K m f fun G b => aux_lem_16016 h_step_49238.1 h_step_35845 (aux_lem_29681 _) (h_step_31865 G b)
  obtain ⟨h', b'⟩ := aux_lem_2095 aux_sym_7314 l' K m' f' (x := z.comp x') fun G b' => of_det_lem_7 (aux_decl_667 h_step_43865 z) (IsRegular.of_ne_zero fun n => by
    obtain ⟨t1, -, _, _, -, q, t⟩ := t
    exact (aux_sym_9398 q t1 t).ne_zero (((aux_decl_329 e).map_det (Γ.map z)).symm.trans (by rw [n, map_zero])))
    ((show G * _ = _ from cm _ _ z _ G P h_step_27737 b b') ▸ aux_sym_3805 (aux_decl_667 (aux_decl_667 h_step_43865 z) _) (aux_decl_667 (aux_decl_311.1 f) _))
  exact ⟨aux_decl_137 aux_sym_6833 t t' v, aux_decl_48 K.hp.2 aux_sym_4369.del m l f aux_sym_6833 m' (of_prime_lem_86 aux_decl_168 ev) t fun r k => by
    have := aux_eq_lem_13763 (e.ι.comp z) U.j x x' Γ r
    rw [aux_sym_5621] at this
    rw [← this, aux_lem_465 U.pad fun i => aux_sym_6886 i r fun α y _ _ _ o t => k α y _ _ _ o t ▸ dvd_zero _, map_zero],
    aux_sym_8244 K.hp.2 aux_sym_4369.del m l f aux_sym_6833 m' aux_sym_7314 l' f' t h h' (cm _ _ z _ _ P h_step_27737 b b')⟩

end aux_sym_6671.aux_sym_6390.aux_sym_1455
