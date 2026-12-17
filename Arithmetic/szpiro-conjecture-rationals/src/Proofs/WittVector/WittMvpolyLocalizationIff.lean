module
public import Proofs.WittVector.WittMvpolyPoly20

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.Loc
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.aux_sym_10678.Core

variable {p : ℕ} [Fact p.Prime]

section h_step_40932
variable {S : Type} [CommRing S]

theorem witt_iff_lem_2 {n : ℕ} {a b : WittVector p S} :
    AuxNs4661 n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  constructor
  · intro h
    exact TruncatedWittVector.ext fun k => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
      exact h k k.isLt
  · intro h k hk
    have := congrArg (TruncatedWittVector.coeff ⟨k, hk⟩) h
    simpa only [WittVector.coeff_truncate] using this

omit [Fact p.Prime] [CommRing S] in
theorem of_witt_lem_33 {n : ℕ} {a b : WittVector p S} (h : AuxNs4661 n a b) : AuxNs4661 n b a :=
  fun k hk => (h k hk).symm

omit [Fact p.Prime] [CommRing S] in
theorem of_witt_lem_18 {n : ℕ} {a b c : WittVector p S} (h₁ : AuxNs4661 n a b) (h₂ : AuxNs4661 n b c) : AuxNs4661 n a c :=
  fun k hk => (h₁ k hk).trans (h₂ k hk)

theorem of_witt_lem_55 {n : ℕ} {a a' c c' : WittVector p S} (ha : AuxNs4661 n a a') (hc : AuxNs4661 n c c') :
    AuxNs4661 n (a * c) (a' * c') := by
  rw [witt_iff_lem_2] at ha hc ⊢
  rw [map_mul, map_mul, ha, hc]

theorem of_ring_hom_lem_222 {S' : Type} [CommRing S'] (f : S →+* S') {n : ℕ} {a b : WittVector p S} (h : AuxNs4661 n a b) :
    AuxNs4661 n (WittVector.map f a) (WittVector.map f b) := fun k hk => by
  rw [WittVector.map_coeff, WittVector.map_coeff, h k hk]

theorem witt_aeval_eq_of_mvpoly_lem_4 {ι : Type} (n : ℕ) (x : ι → WittVector p S) (P : MvPolynomial ι ℤ) :
    WittVector.truncate n (aeval x P) = aeval (fun l => WittVector.truncate n (x l)) P :=
  MvPolynomial.comp_aeval_apply x (WittVector.truncate n).toIntAlgHom P

theorem aeval_of_witt_mvpoly_lem_3 {ι : Type} {n : ℕ} {x x' : ι → WittVector p S} (h : ∀ l, AuxNs4661 n (x l) (x' l))
    (P : MvPolynomial ι ℤ) : AuxNs4661 n (aeval x P) (aeval x' P) := by
  have hf : (fun l => WittVector.truncate n (x l)) = fun l => WittVector.truncate n (x' l) :=
    funext fun l => witt_iff_lem_2.mp (h l)
  rw [witt_iff_lem_2, witt_aeval_eq_of_mvpoly_lem_4, witt_aeval_eq_of_mvpoly_lem_4, hf]

theorem witt_of_coeff_lem_3 [CharP S p] (n : ℕ) {a : WittVector p S} (ha : IsUnit (a.coeff 0)) :
    IsUnit (WittVector.truncate n a) := by
  obtain ⟨u, hu⟩ := ha
  let t : WittVector p S := WittVector.teichmuller p (↑u⁻¹ : S)
  let m : WittVector p S := 1 - a * t
  have hm0 : m.coeff 0 = 0 := by
    show WittVector.constantCoeff m = 0
    have ha0 : WittVector.constantCoeff a = ↑u := hu.symm
    have aux_sym_9449 : WittVector.constantCoeff t = ↑u⁻¹ := WittVector.teichmuller_coeff_zero p _
    simp only [m, map_sub, map_one, map_mul, ha0, aux_sym_9449, Units.mul_inv, sub_self]
  have hm : ∀ k, aux_sym_6310.WittMvpolyNs16.Z k (m ^ k) := by
    intro k
    induction k with
    | zero => exact fun l hl => absurd hl (Nat.not_lt_zero l)
    | succ k ih =>
      rw [pow_succ]
      refine aux_sym_6310.WittMvpolyNs16.Z.mul ih fun l hl => ?_
      obtain rfl : l = 0 := by omega
      exact hm0
  have hnil : IsNilpotent (WittVector.truncate n m) := ⟨n, by
    rw [← map_pow]
    exact TruncatedWittVector.ext fun l => by
      rw [WittVector.coeff_truncate, hm n l l.isLt, TruncatedWittVector.coeff_zero]⟩
  have h1 := hnil.isUnit_one_sub
  have h2 : 1 - WittVector.truncate n m = WittVector.truncate n a * WittVector.truncate n t := by
    rw [← map_one (WittVector.truncate n), ← map_sub, ← map_mul]
    simp [m]
  rw [h2] at h1
  exact isUnit_of_mul_isUnit_left h1

theorem of_witt_coeff_lem_4 [CharP S p] {n : ℕ} {a c c' : WittVector p S} (ha : IsUnit (a.coeff 0))
    (h : AuxNs4661 n (a * c) (a * c')) : AuxNs4661 n c c' := by
  rw [witt_iff_lem_2, map_mul, map_mul] at h
  exact witt_iff_lem_2.mpr ((witt_of_coeff_lem_3 n ha).mul_left_cancel h)

end h_step_40932

section Evaluation
variable {K : Type} [CommRing K] {ι : Type}

omit [Fact p.Prime] in
theorem aux_eq_lem_8218 {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S] {z z' : aux_sym_3628 p ι S}
    (h : ∀ l, AuxNs4661 (dep l) (z l) (z' l)) (Q : AuxStruct4 K dep) : ev K dep z Q = ev K dep z' Q := by
  have hf : (fun v : aux_sym_384 dep => (z v.1.1).coeff v.1.2) = fun v => (z' v.1.1).coeff v.1.2 :=
    funext fun v => h v.1.1 v.1.2 v.2
  simp only [ev, hf]

theorem eq_of_alg_hom_lem_31 {dep : ι → ℕ} {S S' : Type} [CommRing S] [CommRing S'] [Algebra K S] [Algebra K S']
    (f : S →ₐ[K] S') (z : aux_sym_3628 p ι S) (Q : AuxStruct4 K dep) : ev K dep (aux_sym_3628.map f.toRingHom z) Q = f (ev K dep z Q) := by
  simp only [ev, aux_sym_3628.map, MvPolynomial.comp_aeval_apply, WittVector.map_coeff]
  rfl

theorem aux_lem_20406 {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S] (x : aux_sym_3628 p ι S) (l : ι) :
    AuxNs4661 (dep l) (aux_sym_3628.map (ev K dep x).toRingHom (aux_sym_3790 p dep K) l) (x l) := by
  intro k hk
  show (WittVector.map _ (aux_sym_3790 p dep K l)).coeff k = _
  rw [WittVector.map_coeff]
  have hu : (aux_sym_3790 p dep K l).coeff k = X (⟨(l, k), hk⟩ : aux_sym_384 dep) := by
    show (if h : k < dep l then X (⟨(l, k), h⟩ : aux_sym_384 dep) else 0) = _
    simp only [hk, ↓reduceDIte]
  rw [hu]
  exact MvPolynomial.aeval_X _ _

theorem witt_aeval_eq_of_mvpoly_lem_5 {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (z : aux_sym_3628 p ι S)
    (P : MvPolynomial ι ℤ) : aeval (aux_sym_3628.map f z) P = WittVector.map f (aeval z P) :=
  (MvPolynomial.comp_aeval_apply z (WittVector.map f).toIntAlgHom P).symm

theorem coeff_aeval_eq_of_mvpoly_lem_21 {n : ℕ} {S : Type} [CommRing S] [Algebra K S] (x : aux_sym_3628 p ι S) (P : MvPolynomial ι ℤ)
    {k : ℕ} (hk : k < n) :
    (aeval x P).coeff k = ev K (fun _ => n) x ((aeval (aux_sym_3790 p (fun _ : ι => n) K) P).coeff k) := by
  have h := aeval_of_witt_mvpoly_lem_3 (fun l => aux_lem_20406 (K := K) (dep := fun _ : ι => n) x l) P
  rw [← h k hk, witt_aeval_eq_of_mvpoly_lem_5, WittVector.map_coeff]
  rfl

end Evaluation

end aux_sym_5167.aux_sym_10678.Loc

open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.aux_sym_10678.Core aux_sym_4249.aux_sym_1256 in
theorem aux_sym_5167.aux_sym_10678.Loc.aux_decl_903 : aux_sym_5167.aux_sym_10678.Loc.mvpolyAevalDef_89 := by
  intro p _ σ ν ζ n D b i Q₀ R Ω _ _ j y hn hj h_step_49023
  set U := aux_sym_3790 p (fun _ : σ ⊕ ν => n) (aux_sym_7932 p) with hU
  set d : AuxStruct4 (aux_sym_7932 p) (fun _ : σ ⊕ ν => n) := (aeval U D).coeff 0 with h_step_42880
  have hx0 : ∀ (S : Type) [CommRing S] [Algebra (aux_sym_7932 p) S] (x : aux_sym_3628 p (σ ⊕ ν) S),
      (aeval x D).coeff 0 = ev (aux_sym_7932 p) (fun _ : σ ⊕ ν => n) x d :=
    fun S _ _ x => coeff_aeval_eq_of_mvpoly_lem_21 x D hn
  have h_step_4516 : j d = (aeval (aux_sym_3628.map j.toRingHom U) D).coeff 0 := by
    rw [witt_aeval_eq_of_mvpoly_lem_5, WittVector.map_coeff]
    rfl
  by_cases aux_sym_6653 : (aeval (aux_sym_3628.map j.toRingHom U) D).coeff 0 = 0
  · have hd : d = 0 := hj (by rw [h_step_4516, aux_sym_6653, map_zero])
    intro S _ _ x y' hunit _
    rw [hx0, hd, map_zero] at hunit
    have : Subsingleton S := subsingleton_of_zero_eq_one (isUnit_zero_iff.mp hunit)
    exact Subsingleton.elim _ _
  obtain ⟨hB, hC⟩ := h_step_49023.resolve_left aux_sym_6653
  have hd : d ≠ 0 := fun h => aux_sym_6653 (by rw [← h_step_4516, h, map_zero])
  have h_step_4536 : IsUnit (j d) := IsUnit.mk0 _ (by rw [h_step_4516]; exact aux_sym_6653)
  have aux_sym_5406 : ∀ s : Submonoid.powers d, IsUnit (j s) := by
    rintro ⟨s, hs⟩
    obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hs
    simpa only [map_pow] using h_step_4536.pow k
  let j' : Localization.Away d →ₐ[aux_sym_7932 p] Ω := IsLocalization.liftAlgHom (M := Submonoid.powers d) aux_sym_5406
  let aux_sym_6811 : AuxStruct4 (aux_sym_7932 p) (fun _ : σ ⊕ ν => n) →ₐ[aux_sym_7932 p] Localization.Away d := IsScalarTower.toAlgHom (aux_sym_7932 p) _ _
  have h_step_47967 : ∀ a, j' (aux_sym_6811 a) = j a := fun a => by
    simp [j', aux_sym_6811, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  have h_step_18950 : Function.Injective (algebraMap (AuxStruct4 (aux_sym_7932 p) (fun _ : σ ⊕ ν => n)) (Localization.Away d)) :=
    IsLocalization.injective (M := Submonoid.powers d) (S := Localization.Away d)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  have h_step_11358 : Function.Injective j' :=
    (IsLocalization.lift_injective_iff (M := Submonoid.powers d) (S := Localization.Away d)
      (g := j.toRingHom) aux_sym_5406).mpr fun a c => ⟨fun h => by rw [h_step_18950 h], fun h => by rw [hj h]⟩
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (aux_sym_7932 p) Ω).injective p
  have : Nontrivial (Localization.Away d) := h_step_18950.nontrivial
  have : CharP (Localization.Away d) p :=
    charP_of_injective_algebraMap (algebraMap (aux_sym_7932 p) (Localization.Away d)).injective p
  set aux_sym_2816 : aux_sym_3628 p (σ ⊕ ν) (Localization.Away d) := aux_sym_3628.map aux_sym_6811.toRingHom U with h_step_47652
  have hDL : IsUnit ((aeval aux_sym_2816 D).coeff 0) := by
    rw [h_step_47652, witt_aeval_eq_of_mvpoly_lem_5, WittVector.map_coeff]
    simpa [aux_sym_6811] using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away d) d
  have hY : ∀ w, ∃ aux_sym_5747 : WittVector p (Localization.Away d), AuxNs4661 n (aeval aux_sym_2816 D * aux_sym_5747) (aeval aux_sym_2816 (b w)) := by
    intro w
    obtain ⟨aux_sym_5747, h_step_35996⟩ := WittVector.truncate_surjective (p := p) (n := n) (R := Localization.Away d)
      ((witt_of_coeff_lem_3 n hDL).unit⁻¹ * WittVector.truncate n (aeval aux_sym_2816 (b w)))
    refine ⟨aux_sym_5747, witt_iff_lem_2.mpr ?_⟩
    rw [map_mul, h_step_35996, ← mul_assoc, IsUnit.mul_val_inv, one_mul]
  choose Y hY using hY
  have h_step_34839 : aux_sym_3628.map j'.toRingHom aux_sym_2816 = aux_sym_3628.map j.toRingHom U := by
    funext l
    refine WittVector.ext fun k => ?_
    simp only [h_step_47652, aux_sym_3628.map, WittVector.map_coeff]
    exact h_step_47967 _
  have h_step_32482 : IsUnit ((aeval (aux_sym_3628.map j.toRingHom U) D).coeff 0) := IsUnit.mk0 _ aux_sym_6653
  have h_step_54846 : ∀ w, AuxNs4661 n (WittVector.map j'.toRingHom (Y w)) (y w) := by
    intro w
    refine of_witt_coeff_lem_4 h_step_32482 ?_
    have h1 := of_ring_hom_lem_222 j'.toRingHom (hY w)
    rw [map_mul, ← witt_aeval_eq_of_mvpoly_lem_5, ← witt_aeval_eq_of_mvpoly_lem_5, h_step_34839] at h1
    rw [hB w]
    exact h1
  have E : aux_sym_6811 (ev (aux_sym_7932 p) (fun _ : σ => n) (fun l => U (.inl l)) Q₀)
      = aux_sym_6811 ((U (.inr i)).coeff 0) ^ p ^ (n - 1) * ev (aux_sym_7932 p) (fun _ : ζ => n) Y R := by
    apply h_step_11358
    have e1 : ev (aux_sym_7932 p) (fun _ : σ => n) (fun l => aux_sym_3628.map j.toRingHom U (.inl l)) Q₀
        = j (ev (aux_sym_7932 p) (fun _ : σ => n) (fun l => U (.inl l)) Q₀) :=
      eq_of_alg_hom_lem_31 j (fun l => U (.inl l)) Q₀
    have aux_sym_7858 : ev (aux_sym_7932 p) (fun _ : ζ => n) y R = j' (ev (aux_sym_7932 p) (fun _ : ζ => n) Y R) := by
      rw [← eq_of_alg_hom_lem_31]
      exact aux_eq_lem_8218 (fun w => of_witt_lem_33 (h_step_54846 w)) R
    rw [map_mul, map_pow, h_step_47967, h_step_47967, ← e1, ← aux_sym_7858]
    simpa only [aux_sym_3628.map, WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hC
  intro S _ _ x y' hunit heq
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact Subsingleton.elim _ _
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (aux_sym_7932 p) S).injective p
  set φ := ev (aux_sym_7932 p) (fun _ : σ ⊕ ν => n) x with hφ
  have h_step_20666 : IsUnit (φ d) := by
    rw [← hx0 S x]
    exact hunit
  have h_step_33078 : ∀ s : Submonoid.powers d, IsUnit (φ s) := by
    rintro ⟨s, hs⟩
    obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hs
    simpa only [map_pow] using h_step_20666.pow k
  let φ' : Localization.Away d →ₐ[aux_sym_7932 p] S := IsLocalization.liftAlgHom (M := Submonoid.powers d) h_step_33078
  have h_step_16845 : ∀ a, φ' (aux_sym_6811 a) = φ a := fun a => by
    simp [φ', aux_sym_6811, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  have hUx : ∀ l, AuxNs4661 n (aux_sym_3628.map φ.toRingHom U l) (x l) := fun l =>
    aux_lem_20406 (K := aux_sym_7932 p) (dep := fun _ : σ ⊕ ν => n) x l
  have h_step_55041 : ∀ l, AuxNs4661 n (aux_sym_3628.map φ'.toRingHom aux_sym_2816 l) (x l) := by
    intro l
    have e : aux_sym_3628.map φ'.toRingHom aux_sym_2816 l = aux_sym_3628.map φ.toRingHom U l := by
      refine WittVector.ext fun k => ?_
      simp only [h_step_47652, aux_sym_3628.map, WittVector.map_coeff]
      exact h_step_16845 _
    rw [e]
    exact hUx l
  have h_step_2905 : ∀ w, AuxNs4661 n (WittVector.map φ'.toRingHom (Y w)) (y' w) := by
    intro w
    refine of_witt_coeff_lem_4 hunit (of_witt_lem_18 ?_ (of_witt_lem_33 (heq w)))
    have h1 := of_ring_hom_lem_222 φ'.toRingHom (hY w)
    rw [map_mul, ← witt_aeval_eq_of_mvpoly_lem_5, ← witt_aeval_eq_of_mvpoly_lem_5] at h1
    exact of_witt_lem_18 (of_witt_lem_55 (of_witt_lem_33 (aeval_of_witt_mvpoly_lem_3 h_step_55041 D)) fun _ _ => rfl)
      (of_witt_lem_18 h1 (aeval_of_witt_mvpoly_lem_3 h_step_55041 (b w)))
  have e1 : ev (aux_sym_7932 p) (fun _ : σ => n) (fun l => x (.inl l)) Q₀
      = φ' (aux_sym_6811 (ev (aux_sym_7932 p) (fun _ : σ => n) (fun l => U (.inl l)) Q₀)) := by
    rw [h_step_16845, ← eq_of_alg_hom_lem_31]
    exact aux_eq_lem_8218 (fun l => of_witt_lem_33 (hUx (.inl l))) Q₀
  have e2 : (x (.inr i)).coeff 0 = φ' (aux_sym_6811 ((U (.inr i)).coeff 0)) := by
    rw [h_step_16845, ← (hUx (.inr i)) 0 hn]
    simp [aux_sym_3628.map, WittVector.map_coeff]
  have aux_sym_7858 : ev (aux_sym_7932 p) (fun _ : ζ => n) y' R = φ' (ev (aux_sym_7932 p) (fun _ : ζ => n) Y R) := by
    rw [← eq_of_alg_hom_lem_31]
    exact aux_eq_lem_8218 (fun w => of_witt_lem_33 (h_step_2905 w)) R
  rw [e1, e2, aux_sym_7858, E, map_mul, map_pow]
