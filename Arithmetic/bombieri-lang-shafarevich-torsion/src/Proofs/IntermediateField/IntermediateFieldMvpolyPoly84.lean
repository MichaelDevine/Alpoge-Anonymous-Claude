import Proofs.MvPolynomial.MvpolyPolySubgroupNeZero
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyMem2
import Proofs.MvPolynomial.MvpolyPolyMatrix

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_6091.I
open Filter Topology Matrix MvPolynomial
open aux_sym_9078.aux_sym_5475 aux_sym_9078.aux_sym_3096
variable {g M : ℕ}

def aux_sym_2249 (g M : ℕ) : Subgroup (aux_sym_5458 g) := aux_sym_472 g M ⊓ (((Int.castRingHom (ZMod 4)).mapMatrix :
  AuxNs196 g ℤ →+* AuxNs196 g (ZMod 4)).toMonoidHom.comp (symplecticGroup (Fin g) ℤ).subtype).ker

theorem aux_iff_lem_861 {γ : aux_sym_5458 g} : γ ∈ aux_sym_2249 g M ↔ γ ∈ aux_sym_472 g M ∧ AuxNs1940 4 γ.1 1 := and_congr_right' (by
  change (Int.castRingHom (ZMod 4)).mapMatrix γ.1 = 1 ↔ _
  rw [← map_one (Int.castRingHom (ZMod 4)).mapMatrix, ← sub_eq_zero, ← map_sub, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => ZMod.intCast_zmod_eq_zero_iff_dvd _ 4)

theorem aux_eq_lem_14294 (aux_sym_1247 : AuxNs459) (a2 : aux_sym_9078.aux_sym_10) (aux_sym_4350 : aux_sym_5475.aux_sym_2033) {𝒯} (lv : AuxNs5727 g M 𝒯) {c₀ : aux_sym_6119 g M} {T v v'} (h : v ∈ aux_sym_1797 M c₀ T)
    (h' : v' ∈ aux_sym_1797 M c₀ T) (e : complexFinsetOptionDef M c₀ T v = complexFinsetOptionDef M c₀ T v') : ∃ γ ∈ aux_sym_2249 g M, v' = auxDef_2809 γ v := by
  have st := (a2 g M 𝒯 lv).1
  obtain ⟨-, h4, _, _, _, -, -, -, -, -, b⟩ := lv
  obtain ⟨γ, hγ, e⟩ := b.sep _ h.1 _ h'.1 ⟨_, div_ne_zero h'.2.1 h.2.1, funext fun c => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, ← div_eq_iff h'.2.1]
    exact (congrFun e (some c)).symm⟩
  have d : ((4 : ℕ) : ℤ) ∣ (2 * M : ℕ) := Int.natCast_dvd_natCast.2 (h4.mul_left 2)
  have k : ∀ τ ∈ aux_sym_5808 g, aux_sym_47 (-γ.1) τ = aux_sym_47 γ.1 τ := fun τ hτ => by
    obtain ⟨a, b, c, d⟩ := aux_sym_1247 g
    rw [a, a, show aux_sym_345 (-γ.1) = -1 * aux_sym_345 γ.1 by ext; simp [aux_sym_345], ((d _ (b γ).1).2 τ hτ).2.2 _
      (SymplecticGroup.neg_mem (one_mem _)), (c _).2]
  replace e := (((aux_sym_4350 g).2.1 v').1.symm.trans (congrArg aux_sym_1184 e))
  obtain c | c := b.aux_sym_6874 γ hγ
  · exact ⟨γ, aux_iff_lem_861.2 ⟨hγ, fun i j => d.trans (c i j)⟩, e⟩
  · refine ⟨⟨-γ.1, SymplecticGroup.neg_mem γ.2⟩, aux_iff_lem_861.2 ⟨(st _).2 fun τ hτ => (k τ hτ).symm ▸
      (st γ).1 hγ τ hτ, fun i j => ?_⟩, e.trans (congrArg aux_sym_1184 (k _ h.1).symm)⟩
    have := (d.trans (c i j)).neg_right
    rwa [← Matrix.neg_apply, sub_neg_eq_add, neg_add'] at this

theorem prod_eq_of_finset_card_lem (aux_sym_4350 : aux_sym_5475.aux_sym_2033) {c₀ : aux_sym_6119 g M} {T : Finset (aux_sym_6119 g M)} (hT : T.card = 4 ^ g) {τ} (h : τ ∈ aux_sym_5808 g)
    (h0 : aux_sym_9136 M τ c₀ ≠ 0) {x} (e : aux_sym_177 M c₀ τ = x) (hx : ∀ c ∈ T, x c ≠ 0) :
    aux_sym_1184 τ ∈ aux_sym_1797 M c₀ T ∧ complexFinsetOptionDef M c₀ T (aux_sym_1184 τ) = fun o => o.elim (∏ c ∈ T, x c)⁻¹ x := by
  have s := (aux_sym_4350 g).1 τ h
  subst e
  refine ⟨⟨show sym (aux_sym_1184 τ) ∈ aux_sym_5808 g from s.symm ▸ h, s.symm ▸ h0, s.symm ▸ Finset.prod_ne_zero_iff.2 fun c hc =>
    (div_ne_zero_iff.1 (hx c hc)).1⟩, funext fun o => ?_⟩
  simp only [complexFinsetOptionDef, s, aux_sym_177, aux_sym_4076, Finset.prod_div_distrib, Finset.prod_const, hT, inv_div]

theorem eventually_filter_of_mvpoly_lem_7 {σ : Type} (f : MvPolynomial σ ℤ) : ∀ᶠ Y : ℕ in atTop, aux_sym_4958 f Y (2 ^ Y) := by
  obtain ⟨D, B, h⟩ : ∃ D B, aux_sym_4958 f D B := by
    induction f using MvPolynomial.induction_on with
    | C a => exact ⟨_, _, aux_sym_4958.C a⟩
    | add p q hp hq =>
      obtain ⟨D, B, h⟩ := hp
      obtain ⟨D', B', h'⟩ := hq
      exact ⟨_, _, (h.mono (le_max_left D D') le_rfl).add (h'.mono (le_max_right D D') le_rfl)⟩
    | mul_X p i hp => obtain ⟨D, B, h⟩ := hp; exact ⟨_, _, h.mul (aux_sym_4958.X i)⟩
  filter_upwards [eventually_ge_atTop D, (tendsto_pow_atTop_atTop_of_one_lt
    (one_lt_two (α := ℝ))).eventually_ge_atTop B] with Y h1 h2 using h.mono h1 h2

theorem of_mvpoly_lem_49 {σ τ : Type} {f : MvPolynomial σ ℤ} {D B} (h : aux_sym_4958 f D B) (k : σ → τ) :
    aux_sym_4958 (rename k f) D B := fun t ρ h1 h2 => aeval_rename k t f ▸ h _ ρ h1 fun i => h2 _

theorem size (p1 : aux_sym_3096.aux_sym_918) {σ : Type} [Fintype σ] {f : MvPolynomial σ ℤ} {D Y : ℕ} (h : aux_sym_4958 f D (2 ^ D))
    (hY : (Fintype.card σ + 1) * D ≤ Y) : AuxNs32 Y f := by
  classical
  obtain ⟨a, b⟩ := p1 σ f D _ h
  refine ⟨Nat.cast_le.2 (a.trans (le_trans (by nlinarith) hY)),
    (Finset.sum_le_card_nsmul _ _ _ fun μ _ => b μ).trans (le_trans ?_ (Real.exp_le_exp.2 (Nat.cast_le.2 hY)))⟩
  have := Finset.card_le_card_of_injOn (s := f.support) (fun μ : σ →₀ ℕ => (μ : σ → ℕ))
    (t := Fintype.piFinset fun _ => Finset.range (D + 1)) (fun μ hμ => Fintype.mem_piFinset.2 fun i =>
      Finset.mem_range_succ_iff.2 ((monomial_le_degreeOf i hμ).trans ((degreeOf_le_totalDegree f i).trans a)))
    DFunLike.coe_injective.injOn
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ] at this
  rw [nsmul_eq_mul, Nat.cast_mul, Real.exp_nat_mul, pow_succ]
  refine mul_le_mul ((Nat.cast_le.2 this).trans ?_) ?_ (by positivity) (by positivity)
  · push_cast
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
  · rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ zero_le_two (one_add_one_eq_two (R := ℝ) ▸ Real.add_one_le_exp 1) _

section
variable {L : Type} [Field L] [CharZero L] {m n X Z N : ℕ} {S : Fin m → ℂ} {T : Fin (n + 1) → L}
  {ξ : Fin m → L} {ev : aux_sym_4464 T →+* ℂ}

def aux_sym_7939 (T : Fin (n + 1) → L) (ξ : Fin m → L) : Set ((Option (Fin n) → ℂ) × (Fin m → ℂ)) :=
  {x | ∃ φ : aux_sym_4464 T →+* ℂ, x.1 = aux_sym_4323 (fun i => val φ (T i)) ∧ ∀ i, x.2 i = val φ (ξ i)}

theorem aux_lem_18152 (aux_sym_6249 : aux_sym_3096.auxDef_10730) (h : AuxNs400 S X Z T ξ ev N) : IsClosed (aux_sym_7939 T ξ) := by
  choose G _ hG using h.poly
  have a1 := aux_mem_lem_80 h
  let j : MvPolynomial (Fin m) ℚ →+* aux_sym_4464 T := (aeval ξ : _ →ₐ[ℚ] L).toRingHom.codRestrict (aux_sym_4464 T) fun f => by
    induction f using MvPolynomial.induction_on with
    | C a => simpa using aux_mem_lem_207 T a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact mul_mem hp (by simpa using a1 i)
  have aux_sym_6589 : ∀ (φ : aux_sym_4464 T →+* ℂ) i, φ (j (MvPolynomial.X i)) = val φ (ξ i) := fun φ i =>
    (aux_sym_12 φ _).symm.trans (congrArg _ (aeval_X ξ i))
  have hT : ∀ (φ : aux_sym_4464 T →+* ℂ) (s : Fin m → ℂ), (∀ i, s i = val φ (ξ i)) →
      (fun i => val φ (T i)) = fun i => aeval s (G i) := fun φ s h => funext fun i => by
    rw [← hG, aux_sym_10227 φ a1, funext h]
  have aux_sym_1771 : ∀ {R : Type} [CommRing R] [Algebra R ℂ] (f : MvPolynomial (Fin m) R),
      Continuous fun x : (Option (Fin n) → ℂ) × (Fin m → ℂ) => aeval x.2 f := fun f => by
    simp only [aeval_def, eval₂_eq_eval_map]
    exact (continuous_eval _).comp continuous_snd
  convert (isClosed_eq continuous_fst (continuous_pi fun o => aux_sym_1771 (G ((finSuccEquiv n).symm o)))).inter
    (isClosed_biInter fun f (_ : f ∈ {f | j f = 0}) => isClosed_eq (aux_sym_1771 f) (continuous_const (y := 0)))
    using 1
  refine Set.ext fun x => ⟨fun ⟨φ, h1, h2⟩ => ⟨h1.trans (congrArg aux_sym_4323 (hT φ _ h2)), Set.mem_iInter₂.2
    fun f hf => ?_⟩, fun ⟨h1, h2⟩ => ?_⟩
  · exact (RingHom.congr_fun (ringHom_ext' (f := (aeval x.2 : _ →ₐ[ℚ] ℂ).toRingHom) (g := φ.comp j)
      (Subsingleton.elim _ _) fun i => (aeval_X x.2 i).trans ((h2 i).trans (aux_sym_6589 φ i).symm)) f).trans
      ((congrArg φ hf).trans (map_zero φ))
  · obtain ⟨φ, hφ⟩ := aux_sym_6249 _ _ ℂ j (aeval x.2 : _ →ₐ[ℚ] ℂ).toRingHom (fun a => by
      obtain ⟨p, p1, p2⟩ := (aux_sym_10118 ((aux_sym_4464 T).subtype.comp j)).2 fun O hO => aux_iff_lem_386.1 a.2 O
        (fun i => hG i ▸ aux_sym_8037 O (fun k => by simpa [j] using hO (MvPolynomial.X k)) _)
        fun q => by simpa [j] using hO (C q)
      exact ⟨p, p1, Subtype.ext ((Polynomial.hom_eval₂ p j (aux_sym_4464 T).subtype a).trans p2)⟩)
      fun f hf => by have := Set.mem_iInter₂.1 h2 f hf; exact this
    have := fun i => ((aeval_X (R := ℚ) x.2 i).symm.trans (RingHom.congr_fun hφ _).symm).trans (aux_sym_6589 φ i)
    exact ⟨φ, h1.trans (congrArg aux_sym_4323 (hT φ _ this).symm), this⟩

theorem aux_decl_33 [IsAlgClosed L] (aux_sym_6249 : aux_sym_3096.auxDef_10730) (op : auxDef_13882) (h : AuxNs400 S X Z T ξ ev N) {Q : AuxNs2290 (Option (Fin n)) (Fin m)}
    (hQ : ∀ (φ : aux_sym_4464 T →+* ℂ) k, aux_sym_7206 (Q.P k) (aux_sym_4323 fun i => val φ (T i)) (val φ (ξ k)) = 0) {i K} (hK : 0 < K)
    (hi : ξ i ^ K = 1) : AuxNs2654 Q ({x | x.2 i = S i} ∩ aux_sym_7939 T ξ) := by
  classical
  have a1 := aux_mem_lem_80 h
  refine ⟨(isClosed_eq (by fun_prop) continuous_const).inter (aux_lem_18152 aux_sym_6249 h), ?_, ?_, fun w₀ =>
    ⟨_, isCompact_closedBall 0 (2 ^ X * (‖w₀‖ + 1) ^ X), mem_of_superset (Metric.closedBall_mem_nhds w₀
      one_pos) ?_⟩⟩
  · rintro p ⟨-, φ, h1, h2⟩ k
    rw [h1, h2, hQ]
  · rintro ⟨w, s⟩ ⟨h0, φ, rfl, h2⟩ W hW
    obtain rfl : s = _ := funext h2
    filter_upwards [((by fun_prop : Continuous fun (w : Option (Fin n) → ℂ) k => w (finSuccEquiv n k)).tendsto'
      _ _ (by simp [aux_sym_4323])).eventually (op _ _ L T h.basis ξ φ a1 _ (inter_mem hW
        ((continuous_apply i).continuousAt.preimage_mem_nhds (((Polynomial.nthRootsFinset K (1 : ℂ)).erase
          (S i)).finite_toSet.isClosed.isOpen_compl.mem_nhds fun h => (Finset.mem_erase.1 h).1 h0))))]
      with w ⟨ψ, p1, p2, aux_sym_838⟩
    exact ⟨_, p2, by_contra fun h => aux_sym_838 (Finset.mem_erase.2 ⟨h, (Polynomial.mem_nthRootsFinset hK _).2 (by
      rw [← aux_lem_531 ψ (a1 i), hi, aux_lem_319])⟩), ψ, funext fun o => by simp [aux_sym_4323, p1], fun _ => rfl⟩
  · rintro w hw s ⟨-, φ, h1, h2⟩
    refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k =>
      (congrArg norm (h2 k)).trans_le (norm_le_of_ring_hom_complex_lem_18 h φ (le_add_of_nonneg_left (norm_nonneg _))
        (fun l => le_trans ?_ (norm_le_of_mem_closedBall hw)) k))
    simpa [show w = _ from h1, aux_sym_4323] using norm_le_pi_norm w (finSuccEquiv n l)

omit [CharZero L] in
theorem nz {I : AuxStruct7 g M m} {t} (h : Is I X ξ t) (a1 : ∀ i, ξ i ∈ aux_sym_4464 T) : ∃ R, finsetCardDef_52 R ∧ ∀ φ : aux_sym_4464 T →+* ℂ,
    val φ (ξ I.z) ≠ 0 → ∀ j, ∀ c ∈ R, val φ (ξ (cond j I.u' I.u c)) ≠ 0 := by
  obtain ⟨R, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · have : ∀ (φ : aux_sym_4464 T →+* ℂ) i (u : aux_sym_6119 g M → Fin m), ξ i * ∏ c ∈ R, ξ (u c) = 1 →
        ∀ c ∈ R, val φ (ξ (u c)) ≠ 0 := fun φ i u e => by
      replace e := congrArg (val φ) e
      rw [aux_lem_585 φ (a1 _) (prod_mem fun _ _ => a1 _), aux_lem_14696 φ _ fun _ _ => a1 _, aux_lem_319] at e
      exact Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul_eq_one e)
    exact ⟨R, h.1, fun φ _ j => j.rec (this φ _ _ h.2.1) (this φ _ _ h.2.2.1)⟩
  · obtain ⟨-, h1, -, -, h2, -, h3, ⟨R, h4, h5⟩, -⟩ := h
    refine ⟨R, h4, fun φ h0 j c hc => ?_⟩
    obtain ⟨e1, e2⟩ := (h3 c (Finset.disjoint_left.1 h5 hc)).imp (congrArg (val φ)) (congrArg (val φ))
    rw [aux_lem_585 φ (a1 _) (a1 _), aux_lem_319] at e2
    rw [aux_lem_585 φ (pow_mem (a1 _) _) (a1 _), aux_lem_531 φ (a1 _), aux_lem_531 φ (a1 _)] at e1
    rw [show ξ (cond j I.u' I.u c) = ξ (I.u c) from j.rec rfl (h2 c)]
    exact ne_zero_pow h1.ne' (e1 ▸ mul_ne_zero (pow_ne_zero _ h0) (left_ne_zero_of_mul_eq_one e2))

theorem mvpoly_aeval_eq_of_complex_lem_8 (t : Fin (n + 1) → ℂ) (J : MvPolynomial (Fin (n + 1)) ℤ) :
    eval (aux_sym_4323 t) (mvpolyComplexDef_27 (mvpolyOptionDef J)) = aeval t (MvPolynomial.X 0 * J) := by
  rw [mvpolyComplexDef_27, eval_map, mvpolyOptionDef, eval₂_rename, show aux_sym_4323 t ∘ finSuccEquiv n = t from funext fun i => by simp [aux_sym_4323]]
  rfl

end

def aux_sym_8373 {d e : Type} (h : MvPolynomial d ℂ) (𝒞 : Set ((d → ℂ) × (e → ℂ))) (c₀ : aux_sym_6119 g M) (R : Finset (aux_sym_6119 g M))
    (u : aux_sym_6119 g M → e) : Set (aux_sym_953 g d e) :=
  {p | eval p.1 h ≠ 0 ∧ (p.1, p.2.2) ∈ 𝒞 ∧ p.2.1 ∈ aux_sym_1797 M c₀ R ∧
    complexFinsetOptionDef M c₀ R p.2.1 = fun o => o.elim (∏ c ∈ R, p.2.2 (u c))⁻¹ fun c => p.2.2 (u c)}

theorem aux_sym_229 (aux_sym_1247 : AuxNs459) (a2 : aux_sym_9078.aux_sym_10) (aux_sym_4350 : aux_sym_5475.aux_sym_2033) (h_step_14905 : aux_sym_5475.complexAnalyticDef_5) (c0 : aux_sym_5475.AuxNs195) (c2 : aux_sym_5475.auxDef_11752) (d1 : algHomDef_243) (d2 : complexDef_123)
    (pr : auxDef_3002) {𝒯} (lv : AuxNs5727 g M 𝒯) {L : Type} [Field L] [CharZero L] {m n X Y a : ℕ} {I : AuxStruct7 g M m} {c₀ R}
    {T : Fin (n + 1) → L} {ξ : Fin m → L} {J} {Q : AuxNs2290 (Option (Fin n)) (Fin m)} {𝒟}
    (aux_sym_1323 : ¬MvPolynomial.X 0 ∣ J) (sz : AuxNs32 Y (mvpolyOptionDef J)) (dg : J.totalDegree ≤ Y)
    (aux_sym_4257 : Q.h = mvpolyComplexDef_27 (mvpolyOptionDef J) ^ (a + 1)) (aux_sym_9620 : ∀ k, (Q.P k).natDegree ≤ X) (hY : X ^ Fintype.card (Fin m) ≤ Y)
    (aux_sym_3922 : ∀ (σ : L ≃ₐ[AuxNs187 T] L) i, σ (ξ i) ≠ ξ i → ∃ b ∈ aux_sym_4464 T, ∃ k : ℕ, (σ (ξ i) - ξ i) * b = (T 0 * aux_sym_1037 T J) ^ k)
    (b : AuxNs2654 Q 𝒟) (hD : ∀ p ∈ 𝒟, p.2 I.ζ = ex (1 / (8 * M ^ 2)) ∧ p ∈ aux_sym_7939 T ξ)
    (aux_sym_3836 : ∀ j, MvpolySubgroupComplexStruct6 (mvpolyComplexDef_27 (mvpolyOptionDef J)) (aux_sym_8373 (mvpolyComplexDef_27 (mvpolyOptionDef J)) 𝒟 c₀ R (cond j I.u' I.u)) (aux_sym_2249 g M)) {w₀ s₀}
    {v₀ : Bool → complexDef_360 g} (h0 : ∀ j, (w₀, v₀ j, s₀) ∈ aux_sym_8373 (mvpolyComplexDef_27 (mvpolyOptionDef J)) 𝒟 c₀ R (cond j I.u' I.u)) :
    ∃ 𝒮 Γ ρ, AuxNs2555 I c₀ T ξ Y J 𝒮 Γ ρ ∧ (w₀, auxDef_4909 v₀, s₀) ∈ 𝒮 := by
  classical
  have h1 : ∀ {w}, eval w (mvpolyComplexDef_27 (mvpolyOptionDef J)) ≠ 0 → eval w Q.h ≠ 0 := fun h0 => by
    rw [aux_sym_4257, map_pow]; exact pow_ne_zero _ h0
  obtain ⟨Γ', ρ, r1, r2, aux_sym_1252, aux_sym_8663⟩ := pr g _ _ _ _ _ (fun j => ⟨aux_sym_3836 j, fun p hp => hp.2.2.1.1⟩) fun x hx =>
    (b.inj c0 x (h1 hx)).imp fun W h => ⟨h.1, h.2.mono (by
      rintro y ⟨h, _, _, h'⟩; exact ⟨h, h'.2.1⟩)⟩
  obtain ⟨𝒮, hS, h_step_39092⟩ := (exists_eq_right (p := fun S => MvpolySubgroupComplexStruct6 (mvpolyComplexDef_27 (mvpolyOptionDef J)) S Γ')).2 r1
  have p2 : (w₀, auxDef_4909 v₀, s₀) ∈ 𝒮 := h_step_39092.superset ⟨_, rfl, h0⟩
  obtain ⟨Γ, g1, g2, aux_sym_8244⟩ := aux_sym_21 c2 h_step_14905 hS p2
  have sub := fun p (hp : p ∈ _) => h_step_39092.subset (connectedComponentIn_subset 𝒮 (w₀, auxDef_4909 v₀, s₀) hp)
  obtain ⟨-, -, -, aux_sym_3338⟩ := d2 g
  refine ⟨_, Γ, fun j => (ρ j).comp (Subgroup.inclusion g1), ⟨aux_sym_1323, sz, dg, g2, fun p hp => ?_,
    fun γ p hp => ?_, isConnected_connectedComponentIn_iff.2 p2, ⟨fun p hp => (sub p hp).imp fun _ h => h.1,
      fun γ => r2 (Subgroup.inclusion g1 γ)⟩, fun γ hγ x y => ?_, fun j γ => aux_iff_lem_861.1 (aux_sym_1252 j _), fun w => ?_,
    fun p hp => ?_, aux_sym_3922⟩, mem_connectedComponentIn p2⟩
  · obtain ⟨v, e, h⟩ := sub p hp
    exact e ▸ ((aux_sym_3338 v).2 fun j => (h j).2.2.1.1).1
  · obtain ⟨v, e, h⟩ := sub p hp
    have := fun j => ((h_step_14905 g (v j)).2 _ (((aux_sym_3836 j).mem _ (h j)).2 _ (aux_sym_1252 j (Subgroup.inclusion g1 γ)))).2.1
    simp only [aux_decl_162, aux_decl_177, aux_sym_5466, e, ((aux_sym_3338 v).2 fun j => (h j).2.2.1.1).2.2.1 γ.1 _ (r2 (Subgroup.inclusion g1 γ)),
      (aux_sym_3338 _).1]
    exact ⟨this false, this true⟩
  · obtain ⟨f1, f2, -⟩ := d1 g
    obtain ⟨φ, aux_sym_2616, -, -, aux_sym_9157⟩ := f1 ℤ
    obtain ⟨i, p, rfl⟩ := f2 x
    obtain ⟨j, q, rfl⟩ := f2 y
    rw [r2 ⟨γ, g1 hγ⟩, ← aux_sym_2616, ← map_one φ, ← map_sub, aux_sym_2616, aux_sym_9157]
    split_ifs
    exacts [(aux_iff_lem_861.1 (aux_sym_1252 j _)).2 p q, dvd_zero _]
  · obtain ⟨F, f1, f2⟩ := aux_sym_3750 Q aux_sym_9620 w
    generalize connectedComponentIn 𝒮 _ = 𝒞 at sub aux_sym_8244
    have aux_sym_2 := fun s => Classical.epsilon_spec (p := fun v => (w, v, s) ∈ 𝒞)
    refine ⟨(F.filter fun s => ∃ v, (w, v, s) ∈ 𝒞).image fun s => (Classical.epsilon fun v => (w, v, s) ∈ 𝒞, s),
      Nat.cast_le.2 (Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (f1.trans hY))),
      Finset.forall_mem_image.2 fun s hs => aux_sym_2 s (Finset.mem_filter.1 hs).2,
      fun q hq => ?_⟩
    have hq' := aux_sym_2 q.2 ⟨q.1, hq⟩
    obtain ⟨v, e, h⟩ := sub _ hq
    obtain ⟨v', e', h'⟩ := sub _ hq'
    choose δ s1 s2 using fun j => aux_eq_lem_14294 aux_sym_1247 a2 aux_sym_4350 lv (h j).2.2.1 (h' j).2.2.1 ((h j).2.2.2.trans (h' j).2.2.2.symm)
    obtain ⟨γ, hγ⟩ := aux_sym_8663 δ s1
    have : (Classical.epsilon fun v => (w, v, q.2) ∈ 𝒞, q.2) = aux_sym_5466 γ.1 q := Prod.ext (e'.trans (by
      rw [aux_sym_5466, show q.1 = _ from e, ((aux_sym_3338 v).2 fun j => (h j).2.2.1.1).2.2.1 γ.1 _ (r2 γ)]
      exact congrArg auxDef_4909 (funext fun j => hγ j ▸ s2 j))) rfl
    exact ⟨γ.1, aux_sym_8244 _ γ.2 _ hq (this ▸ hq'), Finset.mem_image.2 ⟨q.2, Finset.mem_filter.2
      ⟨f2 (h1 (h true).1) _ (b.root _ (h true).2.1), q.1, hq⟩, this⟩⟩
  · obtain ⟨v, e, h⟩ := sub p hp
    refine ⟨?_, (hD _ (h true).2.1).2⟩
    simp only [aux_decl_162, aux_decl_177, e, (aux_sym_3338 _).1]
    exact ⟨(h _).2.2.1.1, (h _).2.2.1.1, (h _).2.2.1.2.1, (h _).2.2.1.2.1, (hD _ (h true).2.1).1, fun c =>
      ⟨(congrFun (h false).2.2.2 (some c)).symm, (congrFun (h true).2.2.2 (some c)).symm⟩⟩

theorem aux_sym_5928 (aux_sym_1247 : AuxNs459) (a2 : aux_sym_9078.aux_sym_10) (aux_sym_4350 : aux_sym_5475.aux_sym_2033) (h_step_14905 : aux_sym_5475.complexAnalyticDef_5) (c0 : aux_sym_5475.AuxNs195) (aux_sym_741 : aux_sym_5475.auxDef_13623) (c2 : aux_sym_5475.auxDef_11752) (aux_sym_1112 : aux_sym_5475.AuxNs358) (p1 : aux_sym_3096.aux_sym_918)
    (aux_sym_6249 : aux_sym_3096.auxDef_10730) (d1 : algHomDef_243) (d2 : complexDef_123) (pr : auxDef_3002) (eqn : mvpolyFinsetOptionDef_7) (re : auxDef_3761) (aux_sym_2835 : auxDef_8563) (op : auxDef_13882) : auxDef_10081 :=
    fun g M m n lv => by
  classical
  choose 𝓔 aux_sym_10280 E2 using eqn g M lv
  obtain ⟨-, ⟨𝒯, lv, hT⟩, -⟩ := lv
  obtain ⟨aux_sym_2847, R⟩ := re m
  obtain ⟨c, Eq⟩ := aux_sym_2835 n m
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((eventually_filter_of_mvpoly_lem_7 (MvPolynomial.X (none : Option (aux_sym_6119 g M)) ^ (8 * M ^ 2) - 1)).and
    (eventually_all.2 fun c₀ => (𝓔 c₀).eventually_all.2 fun f _ => eventually_filter_of_mvpoly_lem_7 f))
  refine ⟨n + 2 + (c + 1) + (m + (k + 1) * aux_sym_2847), fun L _ _ _ I c₀ t τ τ' S X Z T ξ ev N D aux_sym_5944 => ?_⟩
  have aux_sym_9368 := D.two
  have aux_sym_1403 : ∀ {a}, a ≤ n + 2 + (c + 1) + (m + (k + 1) * aux_sym_2847) → X ^ a ≤ X ^ _ :=
    Nat.pow_le_pow_right (by omega)
  have a1 := aux_mem_lem_80 D.mod
  have aux_sym_6446 : 0 < 8 * M ^ 2 := by have := lv.1; positivity
  have aux_sym_2072 : ∀ j, cond j τ' τ ∈ aux_sym_5808 g ∧ aux_sym_9136 M (cond j τ' τ) c₀ ≠ 0 ∧
      aux_sym_177 M c₀ (cond j τ' τ) = fun c => S (cond j I.u' I.u c) := fun j => j.rec
    ⟨D.loc.1, D.loc.2.2.1, funext fun c => (D.loc.2.2.2.2.2 c).1.symm⟩
    ⟨D.loc.2.1, D.loc.2.2.2.1, funext fun c => (D.loc.2.2.2.2.2 c).2.symm⟩
  have h_step_22281 := D.loc.2.2.2.2.1
  obtain ⟨aux_sym_2778, y2⟩ := hk (X ^ (k + 1)) ((Nat.le_succ k).trans (Nat.lt_pow_self aux_sym_9368).le)
  have xl : X ≤ X ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero X
  replace R := fun (u : aux_sym_6119 g M → Fin m) f h => R _ L S X _ Z T ξ ev N D.mod (aux_sym_9368.trans xl) xl
    (pow_mul X _ aux_sym_2847 ▸ (aux_sym_1403 (by omega)).trans aux_sym_5944) _ (of_mvpoly_lem_49 (f := f) h fun o => Option.elim o I.ζ u)
  obtain ⟨J, a, Q, aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620, aux_sym_4065, aux_sym_3922⟩ := Eq L T D.mod.basis (Fin m) ξ (fun _ => N) (fun _ => 0) X
    (Fintype.card_fin m).le aux_sym_9368 fun i => ⟨D.mod.pos, by simpa using D.mod.hs i,
      aux_sym_2988 D.mod (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))⟩
  have aux_sym_10735 : 1 + X ^ c ≤ X ^ (c + 1) := by
    have := Nat.one_le_pow c X (by omega)
    rw [pow_succ]; nlinarith
  have h_step_35026 := fun Y (h : X ^ (c + 1) ≤ Y) => ((aux_sym_4958.X 0).mul aux_sym_1492).mono (aux_sym_10735.trans h) ((one_mul _).trans_le
    (pow_le_pow_right₀ one_le_two (show X ^ c ≤ Y by omega)))
  have b := aux_decl_33 aux_sym_6249 op D.mod (Q := Q) (fun φ i => aux_sym_4065 φ i _ (by
    simp [aux_lem_585 φ (natCast_mem _ N) (a1 i)])) (i := I.ζ) aux_sym_6446 (sub_eq_zero.1 (by
      simpa using R I.u _ aux_sym_2778 (by
        have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 lv.1.ne'
        simp only [map_sub, map_pow, rename_X, map_one, aeval_X, Option.elim, h_step_22281, ex, sub_eq_zero]
        rw [← Complex.exp_nat_mul]
        convert Complex.exp_two_pi_mul_I using 2
        push_cast
        field_simp)))
  obtain ⟨T₀, h_step_20771, h_step_41731⟩ := nz D.ty a1
  obtain ⟨U, u1, aux_sym_8753, aux_sym_10939⟩ := aux_sym_1112 g M 𝒯 lv c₀ T₀ ((hT _).2 h_step_20771)
  have n0 : ∀ p ∈ aux_sym_7939 T ξ, eval p.1 (mvpolyComplexDef_27 (mvpolyOptionDef J)) ≠ 0 → ∀ j, ∀ c ∈ T₀, p.2 (cond j I.u' I.u c) ≠ 0 := by
    rintro p ⟨φ, h1, h2⟩ h j c hc
    obtain ⟨G, -, e⟩ := D.div
    rw [h1, mvpoly_aeval_eq_of_complex_lem_8, map_mul, aeval_X, e, aux_lem_585 φ (a1 _) (aux_sym_8037 _ a1 G)] at h
    exact h2 _ ▸ h_step_41731 φ (left_ne_zero_of_mul (left_ne_zero_of_mul h)) j c hc
  have aux_sym_3836 := fun j => b.AuxNs334 c0 aux_sym_741 h_step_14905 U (Γ := aux_sym_2249 g M) (u1 ▸ inf_le_left) (by
    rw [aux_sym_8753, aux_sym_10939]; exact fun _ h _ h' => aux_eq_lem_14294 aux_sym_1247 a2 aux_sym_4350 lv h h') aux_sym_4257
    (fun s o => o.elim (∏ c ∈ T₀, s (cond j I.u' I.u c))⁻¹ fun c => s (cond j I.u' I.u c)) fun p hp h => by
      have aux_sym_5420 : ∀ i, AnalyticAt ℂ (fun s : Fin m → ℂ => s i) p.2 := analyticAt_pi_iff.1 analyticAt_id
      refine ⟨analyticAt_pi_iff.2 fun o => o.rec ((Finset.analyticAt_fun_prod _ fun c _ => aux_sym_5420 _).fun_inv
        (Finset.prod_ne_zero_iff.2 (n0 p hp.2 h j))) fun c => aux_sym_5420 _, ?_⟩
      obtain ⟨τ₁, h1, h2, h3⟩ := E2 c₀ (fun c => p.2 (cond j I.u' I.u c)) (fun f hf => by
        obtain ⟨h0, φ, -, h2⟩ := hp
        have := congrArg (val φ) (R (cond j I.u' I.u) f (y2 c₀ f hf) (by
          rw [aeval_rename, ← aux_sym_10280 c₀ _ (aux_sym_2072 j).1 (aux_sym_2072 j).2.1 f hf, (aux_sym_2072 j).2.2, ← h_step_22281]
          exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)))
        rw [aux_sym_10227 φ a1, ← funext h2, aux_sym_290, aeval_rename] at this
        rw [← this, ← h_step_22281, ← show p.2 I.ζ = S I.ζ from h0]
        exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)) ⟨T₀, h_step_20771, n0 p hp.2 h j⟩
      rw [aux_sym_8753, aux_sym_10939]
      exact ⟨_, prod_eq_of_finset_card_lem aux_sym_4350 h_step_20771.1 h1 h2 h3 (n0 p hp.2 h j)⟩
  rw [aux_sym_8753, aux_sym_10939] at aux_sym_3836
  have p0 : (aux_sym_4323 fun i => val ev (T i), S) ∈ aux_sym_7939 T ξ := ⟨ev, rfl, fun i => (D.mod.aux_sym_4299 i).symm⟩
  have p1' : eval (aux_sym_4323 fun i => val ev (T i)) (mvpolyComplexDef_27 (mvpolyOptionDef J)) ≠ 0 := fun h => aux_sym_1323 (by
    rw [(mul_eq_zero.1 (D.mod.indep _ (h_step_35026 Z ((aux_sym_1403 (by omega)).trans aux_sym_5944)) ((mvpoly_aeval_eq_of_complex_lem_8 _ J).symm.trans
      h))).resolve_left (X_ne_zero 0)]
    exact dvd_zero _)
  obtain ⟨𝒮, Γ, ρ, h1, h2⟩ := aux_sym_229 aux_sym_1247 a2 aux_sym_4350 h_step_14905 c0 c2 d1 d2 pr lv aux_sym_1323 (size p1 (of_mvpoly_lem_49 (h_step_35026 _ le_rfl) _)
    (le_trans (by
      rw [Fintype.card_option, Fintype.card_fin, pow_add _ (n + 2)]
      exact Nat.mul_le_mul_right _ (Nat.lt_pow_self aux_sym_9368).le) (aux_sym_1403 (Nat.le_add_right _ _))))
    ((p1 _ J _ _ aux_sym_1492).1.trans (aux_sym_1403 (by omega))) aux_sym_4257 aux_sym_9620 (aux_sym_1403 (by rw [Fintype.card_fin]; omega)) aux_sym_3922 b
    (fun p hp => ⟨hp.1.trans h_step_22281, hp.2⟩) aux_sym_3836 (v₀ := fun j => aux_sym_1184 (cond j τ' τ)) (s₀ := S) fun j =>
      ⟨p1', ⟨rfl, p0⟩, prod_eq_of_finset_card_lem aux_sym_4350 h_step_20771.1 (aux_sym_2072 j).1 (aux_sym_2072 j).2.1 (aux_sym_2072 j).2.2 (n0 _ p0 p1' j)⟩
  have aux_sym_3338 := ((d2 g).2.2.2 fun j => aux_sym_1184 (cond j τ' τ)).1
  exact ⟨J, 𝒮, Γ, ρ, h1, _, h2, rfl, (congrArg sym (aux_sym_3338 false)).trans ((aux_sym_4350 g).1 τ D.loc.1),
    (congrArg sym (aux_sym_3338 true)).trans ((aux_sym_4350 g).1 τ' D.loc.2.1), rfl⟩

end aux_sym_9078.aux_sym_6091.I
