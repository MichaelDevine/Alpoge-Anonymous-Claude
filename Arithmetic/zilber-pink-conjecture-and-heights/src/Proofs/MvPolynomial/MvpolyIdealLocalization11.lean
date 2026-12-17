import Proofs.MvPolynomial.MvpolyMatrixComplex105
import Proofs.MvPolynomial.MvpolyComplexFinset8
import Proofs.MvPolynomial.MvpolySubringSubfieldIff

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.T
open MvPolynomial Filter Topology Set aux_sym_9078.F
open aux_sym_9078 (aux_sym_5591)
open AuxNs1671.T (aux_sym_9434 aux_mem_lem_1626)
open AuxNs1671.M (aux_sym_3067)
open AuxNs1671.AuxNs2628 (aux_lem_7253 aux_lem_28682 aux_lem_29024 aux_lem_28525 aux_sym_9213)
variable {A A' κ κ' : Type}

def AuxNs313 : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) h, P.IsPrime → h ∉ P →
  zeroLocus ℂ P ⊆ closure {y ∈ zeroLocus ℂ P | eval y h ≠ 0}
theorem den (sp : auxDef_10148) (aux_sym_9054 : AuxNs313) [Fintype κ] {R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    (φ : MvPolynomial κ ℂ →ₐ[ℂ] R) {h : R} (h0 : h ≠ 0) :
    zeroLocus ℂ (RingHom.ker φ) ⊆ closure {y | ∃ ψ : R →+* ℂ, ψ h ≠ 0 ∧ ∀ f, ψ (φ f) = eval y f} := by
  have : Algebra.FiniteType φ.range R := .of_restrictScalars_finiteType ℂ _ _
  obtain ⟨⟨_, d, rfl⟩, d0, hd⟩ := sp φ.range R Subtype.val_injective h h0
  refine (aux_sym_9054 κ _ d (RingHom.ker_isPrime φ) fun z => d0 (Subtype.ext z)).trans (closure_mono fun y ⟨u, v⟩ => ?_)
  obtain ⟨χ, e⟩ : ∃ χ : φ.range →+* ℂ, ∀ f, χ (φ.rangeRestrict f) = eval y f :=
    ⟨φ.rangeRestrict.toRingHom.liftOfSurjective φ.rangeRestrict_surjective ⟨eval y, fun f z => u f (congrArg Subtype.val z)⟩,
      fun f => RingHom.liftOfRightInverse_comp_apply _ _ _ _ f⟩
  obtain ⟨ψ, a, b⟩ := hd ℂ χ ((e d).trans_ne v)
  exact ⟨ψ, a, fun f => (b (φ.rangeRestrict f)).trans (e f)⟩
theorem aux_sym_7565 (sp : auxDef_10148) (aux_sym_9054 : AuxNs313) [Fintype κ] [Fintype κ'] {P : Ideal (MvPolynomial κ' ℂ)} (pr : P.IsPrime) (Q : κ → MvPolynomial κ' ℂ) {g h}
    (aux_sym_6713 : g ∉ P) (h0 : h ∉ P) {y : κ → ℂ}
    (hy : ∀ f, (∀ x ∈ zeroLocus ℂ P, eval x g ≠ 0 → eval (fun i => eval x (Q i) / eval x g) f = 0) → eval y f = 0) :
    y ∈ closure {y | ∃ x ∈ zeroLocus ℂ P, eval x g ≠ 0 ∧ eval x h ≠ 0 ∧ y = fun i => eval x (Q i) / eval x g} := by
  have le := powers_le_nonZeroDivisors_of_noZeroDivisors (x := Ideal.Quotient.mk P g) (mt Ideal.Quotient.eq_zero_iff_mem.1 aux_sym_6713)
  let R := Localization.Away (Ideal.Quotient.mk P g)
  have : IsDomain R := IsLocalization.isDomain_localization le
  have : Algebra.FiniteType ℂ R := .trans (S := MvPolynomial κ' ℂ ⧸ P) inferInstance inferInstance
  let ι : MvPolynomial κ' ℂ →+* R := (algebraMap _ R).comp (Ideal.Quotient.mk P)
  obtain ⟨v, aux_sym_1850⟩ : ∃ v, ι g * v = 1 := ⟨_, IsLocalization.Away.mul_invSelf (Ideal.Quotient.mk P g)⟩
  let φ : MvPolynomial κ ℂ →ₐ[ℂ] R := aeval fun i => ι (Q i) * v
  have cc : ∀ z, φ (C z) = ι (C z) := fun z => (algHom_C φ z).trans (IsScalarTower.algebraMap_apply ℂ (MvPolynomial κ' ℂ ⧸ P) R z)
  have key : ∀ (ψ : R →+* ℂ) x, (∀ G, ψ (ι G) = eval x G) → eval x g ≠ 0 ∧ ∀ i, ψ (φ (X i)) = eval x (Q i) / eval x g := fun ψ x e => by
    have := congrArg ψ aux_sym_1850
    rw [map_mul, map_one, e] at this
    exact ⟨left_ne_zero_of_mul_eq_one this, fun i => by rw [aeval_X, map_mul, e, eq_inv_of_mul_eq_one_right this, div_eq_mul_inv]⟩
  refine closure_mono ?_ (den sp aux_sym_9054 φ (h := ι h) (fun z => h0 (Ideal.Quotient.eq_zero_iff_mem.1 (IsLocalization.injective R le
    (z.trans (map_zero _).symm)))) fun f z => hy f fun x u w => ?_)
  · rintro y ⟨ψ, a, b⟩
    have e : ∀ G, ψ (ι G) = eval (fun i => ψ (ι (X i))) G := RingHom.congr_fun (f := ψ.comp ι)
      (ringHom_ext (fun z => ((congrArg ψ (cc z)).symm.trans (b _)).trans ((eval_C z).trans (eval_C z).symm)) fun i => by rw [eval_X]; rfl)
    refine ⟨_, fun G m => (e G).symm.trans ?_, (key ψ _ e).1, e h ▸ a, funext fun i => ((b _).trans (eval_X i)).symm.trans ((key ψ _ e).2 i)⟩
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 m, map_zero, map_zero]
  · obtain ⟨ψ, e⟩ : ∃ ψ : R →+* ℂ, ∀ G, ψ (ι G) = eval x G :=
      ⟨IsLocalization.Away.lift (Ideal.Quotient.mk P g) (g := Ideal.Quotient.lift P (eval x) u) (Ne.isUnit w),
        fun G => IsLocalization.Away.lift_eq _ _ _⟩
    refine (RingHom.congr_fun (f := ψ.comp φ) (ringHom_ext (fun z => ((congrArg ψ (cc z)).trans (e _)).trans
      ((eval_C z).trans (eval_C z).symm)) fun i => ((key ψ x e).2 i).trans (by rw [eval_X])) f).symm.trans ?_
    exact (congrArg ψ z).trans (map_zero _)
theorem of_complex_lem_892 (v : κ → ℂ) : aux_sym_5591 v v := ⟨1, one_ne_zero, (one_smul _ _).symm⟩
theorem hyp (X : Set A) (Θ : A → κ → ℂ) {n : ℕ} {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous n) :
    aux_sym_223 X (aux_sym_4243 Θ) {p ∈ X | eval (Θ p) P = 0} :=
  aux_sym_9434.2 ⟨fun _ u => u.1, fun _ a b => ⟨n, P, h, fun _ u => u.2, fun z => b ⟨a, z⟩⟩⟩

variable (X : Set A) (X' : Set A') (Θ : A → κ → ℂ) (aux_sym_2771 : A' → κ' → ℂ) (J : A → A')
def up (Z : Set A) : Set A' := {w ∈ X' | ∃ p ∈ Z, aux_sym_5591 (aux_sym_2771 (J p)) (aux_sym_2771 w)}
def aux_sym_1254 (W : Set A') : Set A := {q ∈ X | ∃ p ∈ X, aux_sym_5591 (Θ p) (Θ q) ∧ J p ∈ W}
variable [TopologicalSpace A]
structure aux_sym_8690 : Prop where
  aux_sym_1403 : ∃ 𝒯, AuxNs400 X Θ 𝒯
  aux_sym_6072 : ∃ 𝒯, AuxNs400 X' aux_sym_2771 𝒯
  mem : MapsTo J X X'
  cl : aux_sym_223 X' (aux_sym_4243 aux_sym_2771) (up X' aux_sym_2771 J X)
  reg : ∀ p ∈ X, ∃ (m : ℕ) (μ : A → ℂ), μ p ≠ 0 ∧ ∀ i, ∃ Q : MvPolynomial κ' ℂ,
    Q.IsHomogeneous m ∧ ∀ q ∈ X, eval (aux_sym_2771 (J q)) Q = μ q * Θ q i
  fin : ∀ W, aux_sym_223 X' (aux_sym_4243 aux_sym_2771) W → ∃ 𝒞 : Set (Set A'), 𝒞.Finite ∧
    (∀ Y ∈ 𝒞, aux_sym_223 X' (aux_sym_4243 aux_sym_2771) Y ∧ dim X' (aux_sym_4243 aux_sym_2771) Y = dim X' (aux_sym_4243 aux_sym_2771) W) ∧ ∀ q ∈ X, q ∈ aux_sym_1254 X Θ J W ↔ J q ∈ ⋃₀ 𝒞
  aux_sym_1771 : (∀ c, ContinuousOn (Θ · c) X) ∧ ∀ c, ContinuousOn (fun p => aux_sym_2771 (J p) c) X
  aux_sym_8427 : ∀ p ∈ X, ∀ c, Θ p c ≠ 0 → ∃ K ⊆ X, IsCompact K ∧
    ∀ᶠ u in 𝓝 (aux_sym_138 Θ c p), ∀ z ∈ X, Θ z c ≠ 0 → aux_sym_138 Θ c z = u → ∃ q ∈ K, aux_sym_5591 (Θ q) (Θ z)
variable {X X' Θ aux_sym_2771 J} (h : aux_sym_8690 X X' Θ aux_sym_2771 J) {V Z : Set A} {W W' : Set A'}
include h
theorem aux_sym_8690.aux_sym_187 {p q : A} (a : p ∈ X) (b : q ∈ X) : aux_sym_5591 (aux_sym_2771 (J p)) (aux_sym_2771 (J q)) → aux_sym_5591 (Θ p) (Θ q) := by
  rintro ⟨s, s0, e⟩
  obtain ⟨m, μ, m0, k⟩ := h.reg p a
  have w : ∀ i, μ q * Θ q i = s ^ m * μ p * Θ p i := fun i => by
    obtain ⟨Q, u, v⟩ := k i
    rw [← v q b, e, aux_sym_6671.aux_sym_4804.aux_lem_5346 u, v p a, mul_assoc]
  obtain ⟨i, n⟩ := Function.ne_iff.1 (h.aux_sym_1403.choose_spec.ne p a)
  have z := mul_ne_zero (pow_ne_zero m s0) m0
  have q0 : μ q ≠ 0 := left_ne_zero_of_mul ((w i).trans_ne (mul_ne_zero z n))
  exact ⟨s ^ m * μ p / μ q, div_ne_zero z q0, funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← w, mul_div_cancel_left₀ _ q0]⟩
theorem aux_sym_8690.aux_lem_6819 (c : aux_sym_223 X (aux_sym_4243 Θ) Z) : aux_sym_223 X' (aux_sym_4243 aux_sym_2771) (up X' aux_sym_2771 J Z) := aux_sym_9434.2 ⟨fun _ u => u.1, fun w a n => by
  by_cases y : w ∈ up X' aux_sym_2771 J X
  · obtain ⟨-, p, u, v⟩ := y
    obtain ⟨k, P, hP, z, z0⟩ := (aux_sym_9434.1 (AuxNs1671.T.lift (φ' := fun q => aux_sym_2771 (J q)) c h.reg)).2 p u fun m => n ⟨a, p, m, v⟩
    exact ⟨k, P, hP, fun q ⟨_, t, m, e⟩ => (aux_sym_3067 hP e).2 (z t m), mt (aux_sym_3067 hP v).1 z0⟩
  · obtain ⟨k, P, hP, z, z0⟩ := (aux_sym_9434.1 h.cl).2 w a y
    exact ⟨k, P, hP, fun q ⟨o, t, m, e⟩ => z q ⟨o, t, (aux_sym_9434.1 c).1 m, e⟩, z0⟩⟩
theorem aux_sym_8690.ex (c : aux_sym_223 X' (aux_sym_4243 aux_sym_2771) W) (s : W ⊆ up X' aux_sym_2771 J X) {w} (m : w ∈ W) :
    ∃ p ∈ aux_sym_1254 X Θ J W, J p ∈ W ∧ aux_sym_5591 (aux_sym_2771 (J p)) (aux_sym_2771 w) :=
  let ⟨_, p, u, v⟩ := s m
  have t := aux_mem_lem_1626 c m (h.mem u) (aux_lem_7253 v)
  ⟨p, ⟨u, p, u, of_complex_lem_892 _, t⟩, t, v⟩
theorem aux_sym_8690.aux_subset_lem_83 (c : aux_sym_223 X (aux_sym_4243 Θ) Z) (s : W ⊆ up X' aux_sym_2771 J Z) : aux_sym_1254 X Θ J W ⊆ Z := fun _ ⟨a, _, b, e, m⟩ =>
  let ⟨_, _, u, v⟩ := s m
  aux_mem_lem_1626 c (aux_mem_lem_1626 c u b (h.aux_sym_187 ((aux_sym_9434.1 c).1 u) b v)) a e
variable [Fintype κ] [Fintype κ'] [T2Space A] (G : aux_sym_2832.AuxStruct184)
include G
omit [Fintype κ] in
theorem aux_sym_8690.aux_sym_1588 (c : aux_sym_223 X' (aux_sym_4243 aux_sym_2771) W) {K : Set A} (s : K ⊆ X) (k : IsCompact K) : IsCompact (K ∩ aux_sym_1254 X Θ J W) := by
  obtain ⟨𝒞, f, a, b⟩ := h.fin W c
  obtain ⟨T, t, e⟩ := ((G.f.fld_1254 _ _ _ (G.f.fld_1818 _ _ _ _ _ h.aux_sym_6072.choose_spec).1).2.2.1 𝒞 f fun Y u => (a Y u).1).1
  convert k.inter_right (isClosed_biInter (s := T) (f := fun F => K ∩ (fun p => F (J p)) ⁻¹' {0}) fun F u => ?_) using 1
  · exact Set.ext fun q => and_congr_right fun m => (b q (s m)).trans (by
      rw [e]; exact ⟨fun u => mem_biInter fun F v => ⟨m, u.2 F v⟩, fun u => ⟨h.mem (s m), fun F v => (mem_iInter₂.1 u F v).2⟩⟩)
  · obtain ⟨_, P, -, -, rfl⟩ := t u
    exact ((P.continuous_eval.comp_continuousOn (continuousOn_pi.2 h.aux_sym_1771.2)).mono s).preimage_isClosed_of_isClosed k.isClosed
      isClosed_singleton
variable (aux_sym_9054 : AuxNs313)
include aux_sym_9054
theorem aux_sym_8690.aux_lem_1456 (o : auxDef_14139 X' (aux_sym_4243 aux_sym_2771) W) (s : W ⊆ up X' aux_sym_2771 J X) : aux_sym_223 X (aux_sym_4243 Θ) (aux_sym_1254 X Θ J W) :=
    aux_sym_9434.2 ⟨fun _ u => u.1, fun p a n => by_contra fun z => n (by
  have z : ∀ k (P : MvPolynomial κ ℂ), P.IsHomogeneous k → (∀ q ∈ aux_sym_1254 X Θ J W, eval (Θ q) P = 0) → eval (Θ p) P = 0 :=
    fun k P u v => by_contra fun w => z ⟨k, P, u, v, w⟩
  obtain ⟨𝒯, aux_sym_1403⟩ := h.aux_sym_1403
  obtain ⟨h_step_53088, aux_sym_6072⟩ := h.aux_sym_6072
  obtain ⟨c, c0⟩ := Function.ne_iff.1 (aux_sym_1403.ne p a)
  obtain ⟨q₀, b, q0, aux_sym_6643⟩ : ∃ q ∈ X, Θ q c ≠ 0 ∧ J q ∈ W := by_contra fun y => c0 ((eval_X c).symm.trans (z 1 _ (isHomogeneous_X ℂ c)
    fun q ⟨_, t, u, e, m⟩ => (eval_X c).trans (by_contra fun x => y ⟨t, u, aux_lem_28682 e x, m⟩)))
  obtain ⟨m, μ, m0, k⟩ := h.reg q₀ b
  choose Q hQ aux_sym_1855 using k
  obtain ⟨c', c1⟩ := Function.ne_iff.1 (aux_sym_6072.ne _ (h.mem b))
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := (G.f.fld_710 _ _ X' aux_sym_2771 h_step_53088 aux_sym_6072).2 c'
  obtain ⟨pr, hW, T, t, χ⟩ := aux_sym_5336 W o ⟨_, aux_sym_6643, c1⟩
  have ev : ∀ q ∈ X, ∀ i, eval (aux_sym_138 aux_sym_2771 c' (J q)) (Q i) = (aux_sym_2771 (J q) c')⁻¹ ^ m * μ q * Θ q i := fun q u i => by
    rw [mul_assoc, ← aux_sym_1855 i q u, ← aux_sym_6671.aux_sym_4804.aux_lem_5346 (hQ i)]
    exact congrArg (eval · _) (funext fun _ => div_eq_inv_mul _ _)
  have aux_sym_638 : ∀ q ∈ X, eval (aux_sym_138 aux_sym_2771 c' (J q)) (Q c) ≠ 0 → Θ q c ≠ 0 ∧
      (fun i => eval (aux_sym_138 aux_sym_2771 c' (J q)) (Q i) / eval (aux_sym_138 aux_sym_2771 c' (J q)) (Q c)) = aux_sym_138 Θ c q := fun q u v => by
    simp only [ev q u] at v ⊢
    exact ⟨right_ne_zero_of_mul v, funext fun i => mul_div_mul_left _ _ (left_ne_zero_of_mul v)⟩
  have nz : ∀ q ∈ X, eval (aux_sym_2771 (J q)) (.X c' * Q c) ≠ 0 → aux_sym_2771 (J q) c' ≠ 0 ∧ eval (aux_sym_138 aux_sym_2771 c' (J q)) (Q c) ≠ 0 := fun q u v => by
    rw [map_mul, eval_X, aux_sym_1855 c q u, mul_ne_zero_iff] at v
    exact ⟨v.1, by rw [ev q u, mul_assoc]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero v.1)) v.2⟩
  have n0 : eval (aux_sym_2771 (J q₀)) (.X c' * Q c) ≠ 0 := by rw [map_mul, eval_X, aux_sym_1855 c _ b]; exact mul_ne_zero c1 (mul_ne_zero m0 q0)
  have hc := (isHomogeneous_X ℂ c').mul (hQ c)
  suffices cl : aux_sym_138 Θ c p ∈ closure (aux_sym_138 Θ c '' {z ∈ aux_sym_1254 X Θ J W | Θ z c ≠ 0}) by
    obtain ⟨K, s1, s2, aux_sym_7098⟩ := h.aux_sym_8427 p a c c0
    obtain ⟨q, ⟨u, -, q', u', e', v⟩, w, e⟩ := AuxNs1671.AuxNs2628.aux_sym_205 (W := aux_sym_1254 X Θ J W) (h.aux_sym_1588 G o.1 s1 s2) (fun x u => aux_sym_1403.ne x (s1 u.1))
      (fun c => (h.aux_sym_1771.1 c).mono fun x u => s1 u.1) (aux_sym_7098.mono fun y u x ⟨v, t, t1, t2, aux_sym_9222⟩ w e => let ⟨q, k, l⟩ := u x v w e
        ⟨q, ⟨k, s1 k, t, t1, aux_lem_29024 t2 (aux_lem_7253 l), aux_sym_9222⟩, l⟩) cl
    exact ⟨a, q', u', aux_lem_29024 e' (aux_lem_28525 w c0 e), v⟩
  refine closure_mono ?_ (aux_sym_7565 G.f.fld_216 aux_sym_9054 pr Q (fun x => (nz _ b n0).2 (aux_sym_9213.1 x _ aux_sym_6643 c1)) χ fun f y => ?_)
  · rintro _ ⟨x, u, v, w, rfl⟩
    obtain ⟨y, aux_sym_2778, -, rfl⟩ := (aux_sym_5555 _ fun f u => aux_sym_9213.2 fun y v => aux_sym_9213.1 u y ((aux_sym_9434.1 o.1).1 v)).1 x u ⟨T, t, by
      simpa only [map_prod, eval_X] using w⟩
    obtain ⟨q, aux_sym_1323, -, aux_sym_4257⟩ := h.ex o.1 s (hW.le aux_sym_2778)
    rw [show aux_sym_138 aux_sym_2771 c' y = aux_sym_138 aux_sym_2771 c' (J q) from funext (aux_sym_2832.C.aux_lem_30461 aux_sym_4257 c')] at v ⊢
    exact ⟨q, ⟨aux_sym_1323, (aux_sym_638 q aux_sym_1323.1 v).1⟩, (aux_sym_638 q aux_sym_1323.1 v).2.symm⟩
  · obtain ⟨n, F, f1, f2⟩ := aux_sym_2832.C.mvpoly_complex_iff_lem_7 f c
    refine (f2 _).1 (z n F f1 fun q u => (h.aux_subset_lem_83 (hyp X Θ f1) ((o.2.2 _ _ (h.aux_lem_6819 (hyp X Θ f1)) (hyp X' aux_sym_2771 hc) fun w v =>
      or_iff_not_imp_right.2 fun x => ?_).resolve_right fun x => n0 (x aux_sym_6643).2) u).2) c0
    obtain ⟨t, ⟨t1, -⟩, t2, aux_sym_9222⟩ := h.ex o.1 s v
    obtain ⟨r1, r2⟩ := nz t t1 fun e => x ⟨(s v).1, (aux_sym_3067 hc aux_sym_9222).2 e⟩
    exact ⟨(s v).1, t, ⟨t1, (f2 _).2 fun _ => (congrArg (eval · f) (aux_sym_638 t t1 r2).2).symm.trans
      (y _ (fun P u => aux_sym_9213.1 u _ t2 r1) r2)⟩, aux_sym_9222⟩)⟩
theorem aux_sym_8690.aux_lem_10520 (o : auxDef_14139 X' (aux_sym_4243 aux_sym_2771) W) (s : W ⊆ up X' aux_sym_2771 J X) : auxDef_14139 X (aux_sym_4243 Θ) (aux_sym_1254 X Θ J W) :=
  ⟨h.aux_lem_1456 G aux_sym_9054 o s, let ⟨_, m⟩ := o.2.1; (h.ex o.1 s m).imp fun _ u => u.1, fun _ _ y z t =>
    (o.2.2 _ _ (h.aux_lem_6819 y) (h.aux_lem_6819 z) fun _ m => let ⟨p, u, _, v⟩ := h.ex o.1 s m
      (t u).imp (fun k => ⟨(s m).1, p, k, v⟩) fun k => ⟨(s m).1, p, k, v⟩).imp (h.aux_subset_lem_83 y) (h.aux_subset_lem_83 z)⟩
theorem aux_sym_8690.aux_eq_lem_2097 (o : auxDef_14139 X' (aux_sym_4243 aux_sym_2771) W) (s : W ⊆ up X' aux_sym_2771 J X) : dim X (aux_sym_4243 Θ) (aux_sym_1254 X Θ J W) = dim X' (aux_sym_4243 aux_sym_2771) W := by
  obtain ⟨-, -, aux_sym_1186, -, aux_sym_9878⟩ := G.f.fld_1254 _ _ _ (G.f.fld_1818 _ _ _ _ _ h.aux_sym_1403.choose_spec).1
  obtain ⟨m1, aux_sym_1112, aux_sym_9946, aux_sym_3185, aux_sym_8362⟩ := G.f.fld_1254 _ _ _ (G.f.fld_1818 _ _ _ _ _ h.aux_sym_6072.choose_spec).1
  have mono : ∀ {Y Y' : Set A'}, Y ⊆ Y' → aux_sym_1254 X Θ J Y ⊆ aux_sym_1254 X Θ J Y' := fun t _ ⟨a, p, b, e, m⟩ => ⟨a, p, b, e, t m⟩
  have le : ∀ n W, auxDef_14139 X' (aux_sym_4243 aux_sym_2771) W → W ⊆ up X' aux_sym_2771 J X → n ∈ aux_decl_20 X (aux_sym_4243 Θ) (aux_sym_1254 X Θ J W) → n ≤ dim X' (aux_sym_4243 aux_sym_2771) W := by
    intro n
    induction n with
    | zero => exact fun _ _ _ _ => Nat.zero_le _
    | succ n ih =>
      rintro W o s ⟨c, c1, c2⟩
      obtain ⟨v, t⟩ := c2 (Fin.last n).castSucc
      obtain ⟨f, e⟩ := aux_sym_1112 _ (m1 _ _ o.1 (h.aux_lem_6819 v.1))
      obtain ⟨_, ⟨Y, ⟨⟨aux_sym_2778, y2⟩, -⟩, rfl⟩, y⟩ := (aux_sym_1186 _ (f.image (aux_sym_1254 X Θ J)) (forall_mem_image.2 fun Y y =>
        h.aux_lem_1456 G aux_sym_9054 y.1.1 fun w m => s (y.1.2 m).1)).2 _ v fun q m => by
          obtain ⟨a, p, b, k, l⟩ := t m
          obtain ⟨Y, y, u⟩ := e.le ⟨l, h.mem b, p, aux_mem_lem_1626 v.1 m b (aux_lem_7253 k), of_complex_lem_892 _⟩
          exact ⟨_, ⟨Y, y, rfl⟩, a, p, b, k, u⟩
      refine (ih Y aux_sym_2778 (fun w m => s (y2 m).1) ⟨fun i => c i.castSucc, c1.comp Fin.strictMono_castSucc, fun i =>
        ⟨(c2 _).1, Subset.trans (c1.monotone (Fin.castSucc_le_castSucc_iff.2 i.le_last)) y⟩⟩).trans_lt ((aux_sym_8362 Y aux_sym_2778).2 W o
        ⟨fun w m => (y2 m).1, fun k => (c1 (Fin.castSucc_lt_last _)).2 ((c2 _).2.trans (h.aux_subset_lem_83 v.1 fun w m => (y2 (k m)).2))⟩)
  refine le_antisymm (le _ W o s (aux_sym_9878 _ (h.aux_lem_10520 G aux_sym_9054 o s)).1.1) ((aux_sym_9878 _ (h.aux_lem_10520 G aux_sym_9054 o s)).1.2 ?_)
  obtain ⟨c, c1, c2⟩ := (aux_sym_8362 W o).1.1
  refine ⟨fun i => aux_sym_1254 X Θ J (c i), fun i k l => ⟨mono (c1 l).1, fun t => ?_⟩, fun i =>
    ⟨h.aux_lem_10520 G aux_sym_9054 (c2 i).1 ((c2 i).2.trans s), mono (c2 i).2⟩⟩
  obtain ⟨𝒞, f, a, b⟩ := h.fin _ (c2 i).1.1
  obtain ⟨Y, y, u⟩ := (aux_sym_9946 𝒞 f fun Y u => (a Y u).1).2 _ (c2 k).1 fun w m => by
    obtain ⟨p, u, -, v⟩ := h.ex (c2 k).1.1 ((c2 k).2.trans s) m
    obtain ⟨Y, y, z⟩ := (b p u.1).1 (t u)
    exact ⟨Y, y, aux_mem_lem_1626 (a Y y).1 z (s ((c2 k).2 m)).1 v⟩
  exact ((aux_sym_8362 _ (c2 i).1).2 _ (c2 k).1 (c1 l)).not_ge ((aux_sym_3185 _ _ u).trans_eq (a Y y).2)
end AuxNs5875.T
