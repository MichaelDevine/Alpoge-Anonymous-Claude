import Proofs.Valuation.ValuationPolyMatrix5

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs2628.N
open Matrix aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.aux_sym_6424 aux_sym_6671.aux_sym_4504.K aux_sym_6671.aux_sym_4504.A aux_sym_6671.aux_sym_4504.aux_sym_10933
open AuxNs6498 (aux_sym_360 AuxStruct121 aux_sym_10430 aux_sym_79 aux_decl_38 aux_sym_3395 Over aux_sym_7859 AuxStruct9)
variable {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : AuxStruct23 C p} {d M : ℕ} {a b : AuxStruct121 e.v C e.s 3} {α β : aux_sym_5046 D.n ℚ}
  {x : a.R →+* e.v.V} {k : aux_sym_5046 e.s.N e.v.V} {y y' : aux_sym_3583 D.n ℝ} {E E' : Matrix (Fin e.s.N) (Fin D.n) ℂ} {φ : a.R →+* a.R}
  {G : aux_sym_5046 e.s.N a.R}

variable (a) in
def aux_sym_3981 {B : Type} [CommRing B] (ι : a.R →+* B) (aux_sym_7508 : (B →+* e.v.V) → aux_sym_3583 D.n ℝ → aux_sym_5046 D.n ℚ → Prop) (g : Fin (C.r 3) → B) (i : Fin (C.r 3))
    (f : Fin (C.r 3) → a.R) : Prop := ∀ (s : B →+* a.R) φ x y E, ∀ γ ∈ D.aux_sym_5807 3, s.comp ι = .id _ → Lift p φ → x (s (g i)) ≠ 0 →
  (∀ l, s (g l) = s (g i) * φ (f l)) → a.aux_sym_7508 x y E → aux_sym_7508 (x.comp s) y (e.δ * aux_sym_3395 γ.1) → AuxNs6498.aux_sym_2504 e.v C (e.δ * aux_sym_3395 γ.1) y
variable (e) in
def aux_sym_2857 : Prop := ∀ a ∈ e.𝒜 3, ∃ i f, ∃ (B : Type) (_ : CommRing B) (ι : a.R →+* B), ∃ aux_sym_7508 g κ ε, AuxStruct9 a i f ∧
  AuxNs6498.AuxNs1361 a ι aux_sym_7508 g κ ε i (aux_sym_7103 e) ∧ AuxNs6498.derivationIdealRingHomDef_5 a a ι aux_sym_7508 g i f ∧ aux_sym_3981 a ι aux_sym_7508 g i f
theorem eq_of_ring_hom_lem_127 {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [IsIntegrallyClosed R] {η : R →+* S} (j : Function.Injective η)
    {v z : S} (r : IsRegular v) (h : v ∈ η.range) (h' : v * z ∈ η.range) (i : η.IsIntegralElem z) : ∃ y, η y = z := by
  obtain ⟨v, rfl⟩ := h
  obtain ⟨w, q⟩ := h'
  obtain ⟨P, m, u⟩ := i
  have := j.nontrivial
  have i := IsFractionRing.injective R (FractionRing R)
  have n : algebraMap R (FractionRing R) v ≠ 0 := (map_ne_zero_iff _ i).2 fun t => r.ne_zero (t ▸ map_zero η)
  have s := Polynomial.scaleRoots_eval₂_mul (p := P) η z v
  rw [u, mul_zero, ← q, Polynomial.eval₂_at_apply, map_eq_zero_iff _ j] at s
  have t := Polynomial.scaleRoots_eval₂_mul (p := P) (algebraMap R (FractionRing R)) (algebraMap _ _ w / algebraMap _ _ v) v
  rw [mul_div_cancel₀ _ n, Polynomial.eval₂_at_apply, s, map_zero] at t
  obtain ⟨y, c⟩ := IsIntegrallyClosed.isIntegral_iff.1 ⟨P, m, (mul_eq_zero.1 t.symm).resolve_left (pow_ne_zero _ n)⟩
  rw [eq_div_iff n, ← map_mul, mul_comm] at c
  exact ⟨y, r.left ((map_mul η _ _).symm.trans ((congrArg η (i c)).trans q))⟩
theorem aux_lem_11187 (o : (aux_sym_78 a φ G).AuxNs149 p e.H e.μ ⊤) (h : x.comp φ = e.σ'.comp x ∧ G.map x * k = k.map e.σ' * e.G₀) : aux_sym_10993 a φ G x k :=
  ⟨1, h.1 ▸ aux_lem_27110 (e.K.aux_sym_62 o (aux_decl_266 (e := e) e.pad) _) _ _, h.2.trans (one_mul _).symm⟩
theorem aux_iff_lem_732 {g : aux_sym_5046 e.s.N ℂ} : (∃ g' ∈ aux_sym_5566.G e.H ⊤ (⊤ : Subring ℂ), aux_sym_2935 p e.H e.μ ℂ * g = (p : ℂ) • g') ↔ g ∈ aux_sym_5566.G e.H ⊤ ⊤ := by
  have n : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have t : ∀ u, e.H.aux_sym_9569 e.μ u ∈ aux_sym_5566.G e.H ⊤ (⊤ : Subring ℂ) := fun u =>
    Submonoid.mem_sup_left (Submonoid.subset_closure ⟨_, u, trivial, trivial, rfl⟩)
  have q : aux_sym_2935 p e.H e.μ ℂ = (p : ℂ) • e.H.aux_sym_9569 e.μ (Units.mk0 _ n)⁻¹ := by
    rw [aux_sym_7836.AuxNs4060.aux_sym_9569, ← diagonal_smul]
    refine congrArg diagonal (funext fun i => ?_)
    have := abs_le.1 (aux_sym_10933.aux_sym_6537 e.toAuxStruct242 i)
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_sub₀ n]
    simp [div_eq_mul_inv]
  rw [q, smul_mul_assoc]
  refine ⟨fun ⟨g', u, w⟩ => ?_, fun h => ⟨_, mul_mem (t _) h, rfl⟩⟩
  have := mul_mem (t (Units.mk0 _ n)) u
  rwa [← smul_right_injective _ n w, ← mul_assoc, show e.H.aux_sym_9569 e.μ (Units.mk0 _ n) * e.H.aux_sym_9569 e.μ (Units.mk0 _ n)⁻¹ = 1 from
    (diagonal_mul_diagonal _ _).trans (congrArg diagonal (funext fun i => by
      rw [← Units.val_mul, ← mul_zpow, mul_inv_cancel, _root_.one_zpow, Units.val_one])), one_mul] at this
variable (t : AuxStruct249 e) (cr : aux_sym_2857 e)
include t cr
theorem aux_sym_2931 : aux_sym_2678 e := fun a m φ l => by
  obtain ⟨i, f, B, _, ι, aux_sym_7508, g, κ, ε, co, aux_sym_3150, cg, -⟩ := cr a m
  obtain ⟨b, m', h, η, ψ, Γ, n, lc, -, o, -, u, a1, a2⟩ := aux_eq_lem_14515 t m co aux_sym_3150 cg
  obtain ⟨G, φ', o', l', c, Y, w, q⟩ := (use t.ext.1 t.ext.2 _ _ _ (aux_sym_78 a φ 0) _ η (aux_sym_3139 m) aux_sym_1211 (aux_sym_5923 m) h o
    ⟨aux_decl_77, lc.2.1, lc.2.2.2.1, fun z => let ⟨r, k, q⟩ := lc.2.2.1 z; ⟨k, r, q⟩⟩ lc.1.1).2 a1 a2 φ l
  refine ⟨G, o', h, n, fun x k ⟨d, α, c₁, c₂, E, c₃, c₄⟩ v => ?_⟩
  obtain ⟨x', rfl, -⟩ := lc.2.2.2.2.2 _ x e.pad.2 v
  simpa using ((aux_lem_11187 o (u x' k ⟨d, α, c₁, c₂, E, lc.2.2.2.2.1 _ _ _ c₃, c₄⟩)).lift m' (aux_lem_27110 w _ _)).aux_decl_44 m' m lc.1.2 c (aux_sym_3211.2 q)
theorem aux_sym_363 : AuxNs6441 e.H e.μ e.G₀ ∧ ∀ M, ∀ a ∈ e.𝒜 M, ∀ x k, AuxNs231 a x k → ∀ φ, Lift p φ → IsUnit (x (aux_decl_814 e.H e.μ (AuxNs3026 a φ))) := by
  have ex := aux_sym_2931 t cr
  obtain ⟨i, f, B, _, ι, aux_sym_7508, g, κ, ε, co, aux_sym_3150, cg, -⟩ := cr _ e.fld_190.1
  obtain ⟨b, m', h, η, ψ, Γ, -, lc, -, o, fl, u, -⟩ := aux_eq_lem_14515 t e.fld_190.1 co aux_sym_3150 cg
  obtain ⟨x, ⟨k, z⟩, -⟩ := den m' 1 (aux_sym_9431 m').not_dvd_one
  have v := z.aux_decl_416 m'
  have i : AuxNs262 e fun a x _ => ∀ φ, Lift p φ → IsUnit (x (aux_decl_814 e.H e.μ (AuxNs3026 a φ))) := fun _ _ a m b m' η g d α w v o x k _ =>
    ⟨fun s ψ l => (aux_sym_5729 m).elim fun φ l' => (aux_iff_lem_918 ex m m' w v o l' l).1 (s φ l'),
      fun s φ l => (aux_sym_5729 m').elim fun ψ l' => (aux_iff_lem_918 ex m m' w v o l l').2 (s ψ l')⟩
  refine ⟨?_, fun M a m x' k' w => (aux_iff_lem_1462 i m w).2 ((aux_iff_lem_1462 i e.fld_190.1 (z.map m' e.fld_190.1 (Nat.coprime_one_left p) aux_lem_5485 lc.1.2)).1
    fun φ l => (aux_iff_lem_918 ex m' e.fld_190.1 (Nat.coprime_one_left p) aux_lem_5485 lc.1.2 o.pad.2 l).1 (IsUnit.map x ?_))⟩
  · rw [← nonsing_inv_mul_cancel_left _ e.G₀ (det_lem_27 (of_ring_hom_lem_48 v.1 e.σ')), ← (u x k z).2]
    exact aux_sym_3805 (aux_lem_100 (aux_decl_667 v.2 _) (det_lem_27 (of_ring_hom_lem_48 v.1 e.σ'))) (aux_sym_3805 (aux_decl_667 fl x) v.2)
  · rw [(aux_sym_493 ex m' o.pad.2).aux_lem_361 m' ⟨o, 1, (aux_sym_9431 m').not_dvd_one, fun x k z _ => aux_lem_11187 o (u x k z)⟩]
    exact (use e.can e.lt.2.2 _ _ _ o b.R).2.2.2.1 fl
variable (m : a ∈ e.𝒜 3) (l : Lift p φ)
include m l
theorem aux_sym_61 (fl : AuxNs6441 e.H e.μ (AuxNs3026 a φ)) (h : a.aux_sym_7508 x y E) :
    ∃ γ ∈ D.aux_sym_5807 3, AuxNs6498.aux_sym_2504 e.v C (e.δ * aux_sym_3395 γ.1) y ∧ AuxNs6498.aux_sym_6738 a a p φ (AuxNs3026 a φ) (e.δ * aux_sym_3395 γ.1) x y := by
  have ex := aux_sym_2931 t cr
  obtain ⟨i, f, B, _, ι, aux_sym_7508, g, κ, ε, co, aux_sym_3150, cg, aux_sym_8277⟩ := cr a m
  obtain ⟨b, m', r, η, ψ, Γ, -, lc, ⟨s, ε', n, u, w, s1, s2, ⟨v, v1, v2, v3⟩, aux_sym_9858, c1⟩, o, -, z, -⟩ := aux_eq_lem_14515 t m co aux_sym_3150 cg
  have c : ψ.comp η = η.comp φ := RingHom.ext fun r => (den m').eq e.pad.1 aux_sym_10535 aux_decl_77 fun x ⟨k, q⟩ =>
    (DFunLike.congr_fun (z x k q).1 _).trans (DFunLike.congr_fun (aux_sym_6944 ex m ⟨(aux_sym_363 t cr).1, t.aux_sym_5846.1⟩ l fl
      (q.map m' m (Nat.coprime_one_left p) aux_lem_5485 lc.1.2)).1 r).symm
  obtain rfl := ((aux_sym_493 ex m l).pull m' m c lc.1 o.pad.2).aux_lem_361 m' ⟨o, 1, (aux_sym_9431 m').not_dvd_one, fun x k q _ => aux_lem_11187 o (z x k q)⟩
  obtain ⟨-, aux_sym_3558, aux_sym_10120, -, -, h_step_23899⟩ := e.aux_sym_2804 p _ _ _ Fact.out (aux_sym_5923 m)
  have aux_sym_9412 := (h_step_23899 _ η _ ⟨aux_decl_77, lc.2.1, lc.2.2.2.1, fun z => let ⟨r, k, q⟩ := lc.2.2.1 z; ⟨k, r, q⟩⟩).2.1
  have c' : ∀ r, ψ (η r) = η (φ r) := DFunLike.congr_fun c
  rw [(sup_eq_left (a := η.range)).2 (Subring.closure_le.2 (Set.range_subset_iff.2 fun l => ⟨_, (c' (f l)).symm⟩))] at v1 v3
  choose s₀ hs using fun z => eq_of_ring_hom_lem_127 aux_sym_9412 v2 v1 (v3 z) (s1 ▸ (aux_sym_3150.1.to_isIntegral z).map s)
  obtain ⟨s₀, rfl⟩ : ∃ s₀ : B →+* a.R, η.comp s₀ = s := ⟨⟨⟨⟨s₀, aux_sym_9412 (by simp [hs])⟩, fun _ _ => aux_sym_9412 (by simp [hs])⟩, aux_sym_9412 (by simp [hs]),
    fun _ _ => aux_sym_9412 (by simp [hs])⟩, RingHom.ext hs⟩
  replace s1 : s₀.comp ι = .id _ := RingHom.ext fun r => aux_sym_9412 (DFunLike.congr_fun s1 r)
  replace s2 : ∀ l, s₀ (g l) = s₀ (g i) * φ (f l) := fun l => aux_sym_9412 ((s2 l).trans (by rw [map_mul, c']; rfl))
  have h' : a.aux_sym_7508 ((x.comp s₀).comp ι) y E := (congrArg x.comp s1).symm ▸ h
  obtain ⟨_, ⟨γ, g1, γ', g2, rfl⟩, -, q⟩ := aux_lem_29729 aux_sym_3150 h'
  replace q := q _ (inv_mem g2)
  rw [← mul_assoc, ← show aux_sym_5088 _ = _ * aux_sym_3395 _ from aux_lem_23664 _ γ', inv_mul_cancel, aux_eq_lem_11171, one_mul] at q
  obtain ⟨s', j⟩ := aux_sym_187 aux_sym_3150 q
  obtain ⟨E', h₂⟩ := exists_of_complex_lem_49 (ψ := x.comp φ) (s := s' * x (s₀ (g i))) co m ((t.hh ⟨γ, g1, 1, one_mem _,
    ((congrArg (· * _) aux_eq_lem_11171).trans (one_mul _)).symm⟩).1.2.1.2 y (aux_lem_8419 h).choose_spec.1) fun l => (j l).trans (by
      rw [RingHom.comp_apply, s2 l, map_mul, MulMemClass.coe_mul, mul_assoc]; rfl)
  refine ⟨γ, g1, aux_sym_8277 s₀ φ x y E γ g1 s1 l (aux_sym_138 co aux_sym_3150 q h₂).1 s2 h q, E, E', h, h₂, smul_right_injective _
    (pow_ne_zero ε' (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero : (p : ℂ) ≠ 0)) ?_⟩
  refine (smul_comm _ _ _).trans ?_
  simp only [c1 _ _ _ _ _ _ q h' h₂, ← Matrix.smul_mul]
  refine congrArg (· * E) (Matrix.ext fun i j => ?_)
  have : p * ∑ k, s₀ (u k) * φ (w k i j) = p ^ ε' * AuxNs3026 a φ i j := aux_sym_9412 (by simpa [Matrix.sum_apply, c'] using congrFun₂ aux_sym_9858 i j)
  simpa [Matrix.sum_apply] using congrArg (e.v.V.subtype.comp x) this
theorem aux_sym_8267 (aux_sym_5853 : auxDef_12047) (aux_sym_5955 : aux_sym_10369 D e.δ) (fl : AuxNs6441 e.H e.μ (AuxNs3026 a φ)) (c : d.Coprime p) (u : aux_sym_10430 D D d α) (h : a.aux_sym_7508 x (aux_sym_79 α e.c) E) :
    ∃ γ ∈ D.aux_sym_5807 3, ∃ β', aux_sym_10430 D D d β' ∧ e.δ * aux_sym_3395 γ.1 * α = β' * e.δ ∧ AuxNs6498.aux_sym_6738 a a p φ (AuxNs3026 a φ) (e.δ * aux_sym_3395 γ.1) x (aux_sym_79 α e.c) := by
  obtain ⟨k, o⟩ := aux_sym_8822 m c u h
  have o' : AuxNs231 a x k := ⟨d, α, c, u, o⟩
  obtain ⟨α', β, a1, a2, a3, aux_sym_6438, E₁, E', o₁, o₂, q⟩ := t.aux_sym_1032 a m x d α k c u o
  obtain ⟨r1, r2⟩ := aux_sym_6944 (aux_sym_2931 t cr) m ⟨(aux_sym_363 t cr).1, t.aux_sym_5846.1⟩ l fl o'
  obtain ⟨γ, g, -, E₂, E₂', aux_sym_2174, h_step_37520, q'⟩ := aux_sym_61 t cr m l fl h
  obtain ⟨γ₂, g₂, -, rfl⟩ := ((a.fr _ _ _ (r1 ▸ o₂)).2.2 _ _).1 h_step_37520
  rw [← r2, mul_nonsing_inv_cancel_right _ _ (det_lem_27 (o'.aux_decl_416 m).1), aux_lem_361 m o₁ aux_sym_2174, ← complex_eq_lem_569, Matrix.mul_assoc, ← aux_eq_lem_12289] at q
  have tm : ∀ {α β}, aux_sym_10369 D α → aux_sym_10369 D β → aux_sym_10369 D (α * β) := fun s s' z w => by rw [← mulVec_mulVec, s' z w, s z w]
  have := (aux_sym_5853 D C).2 _ _ _ _ _ _ _ (a.fr _ _ _ h_step_37520).2.1 (aux_lem_5129 (aux_lem_11085 g₂) aux_sym_6438.1) (t.hh ⟨γ, g, 1, one_mem _,
    ((congrArg (· * _) aux_eq_lem_11171).trans (one_mul _)).symm⟩).1 (tm ((aux_sym_5853 D C).1 _ g₂) a3) (tm aux_sym_5955 ((aux_sym_5853 D C).1 _ g))
    (smul_right_injective _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero : (p : ℂ) ≠ 0) (q.trans q'.symm))
  exact ⟨γ, g, aux_sym_5088 γ₂ * α', one_mul d ▸ aux_lem_5129 (aux_lem_11085 g₂) a1, by rw [← this, mul_assoc, a2, mul_assoc], E₂, E₂', aux_sym_2174, h_step_37520, q'⟩
theorem aux_lem_608 (ind : auxDef_3543) (inc : ∀ (R k k' : Type) [CommRing R] [IsDomain R] [Field k] [Field k'] (x : R →+* k) (x' : R →+* k') g,
    AuxNs4262 p R → Lie.AuxNs120 e.H.L g → g.map x ∈ aux_sym_5566.G e.H ⊤ ⊤ → g.map x' ∈ aux_sym_5566.G e.H ⊤ ⊤) :
    ∃ g ∈ aux_sym_5566.G e.H ⊤ (⊤ : Subring ℂ), aux_sym_3836 e ((AuxNs3026 a φ).map x) = (p : ℂ) • g := by
  have ex := aux_sym_2931 t cr
  obtain ⟨g, u, q⟩ := (aux_sym_493 ex m l).1.wn
  have z : ∀ x : a.R →+* e.v.V, aux_sym_3836 e ((AuxNs3026 a φ).map x) = aux_sym_2935 p e.H e.μ ℂ * g.map (e.v.V.subtype.comp x) := fun x =>
    (congrArg (Matrix.map · (e.v.V.subtype.comp x)) q).trans (Matrix.map_mul.trans (by rw [eq_of_ring_hom_lem_222]))
  obtain ⟨x', ⟨k, o⟩, -⟩ := den m 1 (aux_sym_9431 m).not_dvd_one
  have := (e.aux_sym_2804 p _ _ _ Fact.out (aux_sym_5923 m)).2.1
  refine z x ▸ aux_iff_lem_732.2 (inc _ _ _ (e.v.V.subtype.comp x') _ g aux_decl_77 u.1 (aux_iff_lem_732.1 (z x' ▸ ?_)))
  obtain ⟨Y, w, s⟩ := o.aux_sym_2167 ex m l
  have v := (aux_sym_3139 m).aux_lem_20795 Fact.out (aux_decl_266 (e := e) e.pad) w.1 w
  have y := inc _ _ _ (IsLocalRing.residue _) e.v.V.subtype Y e.pad v.1.1 (by
    refine Set.mem_of_eq_of_mem (sub_eq_zero.1 ((congrArg _ (map_one (IsLocalRing.residue _).mapMatrix).symm).trans ((map_sub (RingHom.mapMatrix _) Y 1).symm.trans ?_))) (one_mem _)
    exact Matrix.ext fun i j => (IsLocalRing.residue_eq_zero_iff _).2 fun n => aux_sym_10535 (isUnit_of_dvd_unit (v.2 i j) n))
  have r := det_lem_27 (o.aux_decl_416 m).1
  obtain ⟨d, α, c, u, o⟩ := o
  obtain ⟨-, β, -, -, -, aux_sym_6438, E, E', o₁, o₂, q⟩ := t.aux_sym_1032 a m x' d α k c u o
  obtain ⟨g₁, i₁, rfl⟩ := e.F.aux_sym_9570 _ _ a m a m _ _ _ _ _ _ o₁ o₂
  obtain ⟨g₂, i₂, q₂⟩ := ind D _ _ e.H p 1 β _ E e.hH.2.1.symm e.hH.1 Fact.out e.K.hp.2 ((pow_one p).symm ▸ aux_sym_6438.1) aux_sym_6438.2.1
    (a.fr _ _ _ o₁).2.1
  rw [Matrix.mul_assoc, show E * aux_decl_38 β = g₂ * E from q₂, ← Matrix.mul_assoc, ← Matrix.smul_mul] at q
  refine ⟨_, mul_mem y (mul_mem i₁ i₂), ?_⟩
  rw [← mul_smul_comm, eq_of_complex_lem_511 o₁ q, ← mul_nonsing_inv_cancel_right k ((AuxNs3026 a φ).map x') r, s, mul_assoc Y, map_mul]
  rfl
omit m l
theorem aux_decl_111 (aux_sym_5853 : auxDef_12047) (aux_sym_5955 : aux_sym_10369 D e.δ) (ind : auxDef_3543) (inc : ∀ (R k k' : Type) [CommRing R] [IsDomain R] [Field k] [Field k']
    (x : R →+* k) (x' : R →+* k') g, AuxNs4262 p R → Lie.AuxNs120 e.H.L g → g.map x ∈ aux_sym_5566.G e.H ⊤ ⊤ → g.map x' ∈ aux_sym_5566.G e.H ⊤ ⊤) :
    AuxNs6498.AuxStruct248 e.v C e.s e.H e.𝒜 AuxNs3026 e.c e.δ :=
  have ex := aux_sym_2931 t cr
  { aux_sym_1870 := fun _ _ m _ => aux_sym_1870 ex m
    iso := fun _ _ m _ m' _ m'' ι j s s' _ _ => aux_sym_369 ex m m' m'' ι j s s'
    nat := fun _ _ _ m _ m' _ _ _ _ w v o _ => aux_sym_121 ex m m' w v o
    ord := fun _ m _ l f _ _ _ => aux_sym_61 t cr m l (aux_lem_5231.1 f)
    can := fun _ _ m _ _ _ _ l o h => aux_decl_336 ex m l o (aux_sym_1899 (e := e) ▸ h)
    aux_sym_8814 := fun _ _ m _ _ => aux_sym_8814 ex m
    hs := fun _ _ m φ _ _ _ _ l c u o => (aux_sym_8822 m c u o).elim fun _ z => aux_sym_1899 (e := e) ▸ (aux_sym_363 t cr).2 _ _ m _ _ ⟨_, _, c, u, z⟩ φ l
    aux_sym_8267 := fun _ m _ _ _ _ _ l f => aux_sym_8267 t cr m l aux_sym_5853 aux_sym_5955 (aux_lem_5231.1 f)
    inr := fun M a m φ x l => by
      obtain ⟨-, b, m', j, s⟩ := e.F.aux_sym_5807 M a m
      obtain ⟨ψ, h⟩ := ring_hom_eq_lem_63 j φ
      have l' := aux_sym_103 j l h
      change ∃ g ∈ _, aux_sym_3836 e ((AuxNs3026 a φ).map x) = _
      rw [(aux_sym_493 ex m l).aux_lem_361 m ((aux_sym_493 ex m' l').pull m m' (RingHom.ext fun f => (h f).symm) s l)]
      exact aux_lem_608 t cr m' l' (x := x.comp j.toRingHom) ind inc }

end aux_sym_6671.AuxNs2628.N
