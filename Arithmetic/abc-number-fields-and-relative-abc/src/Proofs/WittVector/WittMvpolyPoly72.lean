import Proofs.WittVector.WittNumberFieldPlaceDefs6
import Proofs.WittVector.WittNumberFieldMvpoly62
import Proofs.WittVector.WittMvpolyIdeal3
import Proofs.WittVector.WittMvpolyLinearMapEq
import Foundations.WittVector.WittMvpolyPoly2

section

noncomputable section
namespace aux_sym_5167.V.AuxNs272
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.V.aux_sym_286
open aux_sym_5167.aux_sym_10678.Core (AuxNs400 AuxNs4661)
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 AuxNs210)

def aux_decl_954 {γ Φ B S : Type} {s : ℕ} [CommRing S] (𝓜 : AuxNs400 γ s Φ B) (c : γ → S) (T : Fin s → S)
    (Θ : S) (v : Φ → S) :
    Prop := IsUnit (aux_sym_636 c T 𝓜.dl) ∧ mvpolyPolyEvalDef_14 c T Θ 𝓜.W = 0 ∧ ∀ f, aux_sym_636 c T 𝓜.dl * v f =
        mvpolyPolyEvalDef_14 c T Θ (𝓜.el f)

def AuxNs229 : Prop := ∀ (p : ℕ) [Fact p.Prime] (S ν κ : Type) [CommRing S] [Fintype ν]
    [Fintype κ] [DecidableEq κ]
  (Φ : aux_sym_6310.aux_sym_6440 S) (m c t : ℕ) (N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)), Monotone Φ.F →
  (∀ i a, aux_sym_6310.aux_sym_3264 Φ c m ((N i).coeff a)) →
  (∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l)) →
    ∃ η : aux_sym_3628 p ν (AuxStruct4 S fun _ : κ => m + 1), ∀ i, ∀ j ≤ m,
      (η i).coeff j ∈ submoduleDef_52 p _ S 1 ((p : ℝ) ^ j / p ^ m) ∧
      (∀ J, ((η i).coeff j).coeff J ∈ Φ.F (2 * c * ∑ k, (aux_sym_8248 p J k : ℤ))) ∧
      (η i - eval₂ (WittVector.map C) (Sum.elim η (aux_sym_3790 p _ S)) (N i)).coeff j ∈ submoduleDef_52 p _ S 1 t

def AuxNs4139 : Prop := ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [CharP A p] (n : ℕ)
  (g : Polynomial (WittVector p A)) (θ : WittVector p A), 0 < n → AuxNs4661 n (g.eval θ) 0 →
  IsUnit (((Polynomial.derivative g).eval θ).coeff 0) → ∃ θ', g.eval θ' = 0 ∧ AuxNs4661 n θ' θ

def wittPrimeCoeffDef_6 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K ζ : Type) [Field K] [CharP K p] [Fintype ζ]
    (n k : ℕ)
  (R : AuxNs536 K n ζ), 0 < n → R ∈ submoduleDef_45 p _ K 1 k → ∃ R' : AuxNs536 K n (Option ζ),
      R' ∈ submoduleDef_85 p _ K 1 (n * k : ℕ) ∧
    ∀ (S : Type) [CommRing S] [Algebra K S] (x : WittVector p S) (y : aux_sym_3628 p ζ S),
      ev K _ (fun o : Option ζ => o.elim 1 y * x) R' =
          (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R

def auxDef_950 : Prop := AuxNs210 → wittPrimeCoeffDef_6

end aux_sym_5167.V.AuxNs272

end

end

section

noncomputable section
namespace aux_sym_5167.V.AuxNs272.AuxNs5203
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536)

section weights

def aux_sym_8158 (p : ℕ) {ι : Type} {dep : ι → ℕ} (v : aux_sym_384 dep) : ℤ := (p : ℤ) ^ v.1.2

theorem finsupp_eq_lem_177 {σ : Type} (γ : ℤ) (w : σ → ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => γ * w v) a = γ * Finsupp.weight w a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable {p : ℕ} [Fact p.Prime]

theorem finsupp_le_lem_15 {ι : Type} {dep : ι → ℕ} (a : aux_sym_87 dep) :
    0 ≤ Finsupp.weight (aux_sym_8158 p) a := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonneg fun v _ => by simp only [aux_sym_8158, nsmul_eq_mul]; positivity

theorem finsupp_le_lem_4 {ι : Type} {dep : ι → ℕ} {a : aux_sym_87 dep} (ha : a ≠ 0) :
    1 ≤ Finsupp.weight (aux_sym_8158 p) a := by
  obtain ⟨v, hmem⟩ := Finsupp.support_nonempty_iff.2 ha
  have aux_sym_6589 := Finsupp.mem_support_iff.1 hmem
  rw [Finsupp.weight_apply, Finsupp.sum]
  have hnn : ∀ w ∈ a.support, 0 ≤ a w • aux_sym_8158 p w := fun w _ => by
    simp only [aux_sym_8158, nsmul_eq_mul]; positivity
  refine le_trans ?_ (Finset.single_le_sum hnn hmem)
  simp only [aux_sym_8158, nsmul_eq_mul]
  have h1 : (1 : ℤ) ≤ a v := by exact_mod_cast Nat.one_le_iff_ne_zero.2 aux_sym_6589
  have h2 : (1 : ℤ) ≤ (p : ℤ) ^ v.1.2 :=
      one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  nlinarith

theorem aux_eq_lem_10467 {ι : Type} {n : ℕ} (hn : 0 < n) (a : aux_sym_87 fun _ : ι => n) :
    aux_sym_377 p 1 a * (p : ℝ) ^ (n - 1) = (Finsupp.weight (aux_sym_8158 p) a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = p * p ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  induction a using Finsupp.induction_linear with
  | zero => simp [aux_sym_377]
  | add a b ha hb => rw [aux_lem_25787, add_mul, ha, hb, map_add, Int.cast_add]
  | single v k =>
    rw [aux_sym_377, Finsupp.weight_single, Finsupp.weight_single]
    simp only [Pi.one_apply, one_mul, aux_sym_3308, aux_sym_8158, nsmul_eq_mul]
    push_cast
    rw [hpn, pow_succ]
    field_simp

theorem finsupp_le_lem_20 {ι : Type} {n : ℕ} (hn : 0 < n) {a : aux_sym_87 fun _ : ι => n} {c : ℕ}
    (h : aux_sym_377 p 1 a ≤ c) : Finsupp.weight (aux_sym_8158 p) a ≤ c * (p : ℤ) ^ (n - 1) := by
  have h1 := aux_eq_lem_10467 (p := p) hn a
  have hp : (0 : ℝ) ≤ (p : ℝ) ^ (n - 1) := by positivity
  have h2 : (Finsupp.weight (aux_sym_8158 p) a : ℝ) ≤ (c : ℝ) * (p : ℝ) ^ (n - 1) := by
    rw [← h1]; exact mul_le_mul_of_nonneg_right h hp
  exact_mod_cast h2

theorem le_of_finsupp_lem {ι : Type} {n : ℕ} (hn : 0 < n) {a : aux_sym_87 fun _ : ι => n} {c : ℕ}
    (h : Finsupp.weight (aux_sym_8158 p) a ≤ c * (p : ℤ) ^ (n - 1)) : aux_sym_377 p 1 a ≤ c := by
  have h1 := aux_eq_lem_10467 (p := p) hn a
  have hp : (0 : ℝ) < (p : ℝ) ^ (n - 1) := by have := (Fact.out : p.Prime).pos; positivity
  have h2 : (Finsupp.weight (aux_sym_8158 p) a : ℝ) ≤ (c : ℝ) * (p : ℝ) ^ (n - 1) := by
    exact_mod_cast h
  rw [← h1] at h2
  exact le_of_mul_le_mul_right h2 hp

theorem aux_mem_lem_1207 {K : Type} [Field K] {ι : Type} {n : ℕ} (hn : 0 < n)
    {f : AuxNs536 K n ι} {x : ℤ}
    {c : ℕ} (hf : f ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K (aux_sym_8158 p)).F x) (hx : x ≤ c * (p : ℤ) ^ (n - 1)) :
    f ∈ submoduleDef_45 p _ K 1 c :=
  aux_sym_6919.2 fun a ha => le_of_finsupp_lem hn ((aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.1 hf a ha).trans hx)

end weights

section auxDef_10656
variable {σ τ : Type} (K : Type) [CommRing K] (wz : τ → ℤ) (ws : σ → ℤ)

def auxDef_10656 : aux_sym_6310.aux_sym_6440 (MvPolynomial σ (MvPolynomial τ K)) where
  F x :=
    { carrier := {f | ∀ b, f.coeff b ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K wz).F (x - Finsupp.weight ws b)}
      zero_mem' := by
        intro b
        have h0 : (0 : MvPolynomial σ (MvPolynomial τ K)).coeff b = 0 := rfl
        rw [h0]
        exact zero_mem _
      add_mem' := by
        intro f g hf hg b
        rw [MvPolynomial.coeff_add]
        exact add_mem (hf b) (hg b)
      neg_mem' := by
        intro f hf b
        rw [coeff_neg]
        exact neg_mem (hf b) }
  one := by
    intro b
    classical
    rw [coeff_one]
    split_ifs with h
    · rw [← h, map_zero, sub_zero]
      exact (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K wz).one
    · exact zero_mem _
  mul := by
    intro x y f g hf hg b
    classical
    rw [coeff_mul]
    refine sum_mem fun c hc => ?_
    have e : x + y - Finsupp.weight ws b =
        (x - Finsupp.weight ws c.1) + (y - Finsupp.weight ws c.2) := by
      have hb : c.1 + c.2 = b := Finset.HasAntidiagonal.mem_antidiagonal.1 hc
      rw [← hb, map_add]
      ring
    rw [e]
    exact (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K wz).mul (hf c.1) (hg c.2)

variable {K wz ws}

theorem aux_mono_lem_61 : Monotone (auxDef_10656 K wz ws).F := by
  intro x y hxy f hf b
  exact aux_sym_6310.aux_mono_lem_153 wz (sub_le_sub_right hxy _) (hf b)

theorem aux_mem_lem_2498 {x : ℤ} {a : MvPolynomial τ K} (ha : a ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K wz).F x) :
    (C a : MvPolynomial σ (MvPolynomial τ K)) ∈ (auxDef_10656 K wz ws).F x := by
  intro b
  classical
  rw [coeff_C]
  split_ifs with h
  · rw [← h, map_zero, sub_zero]
    exact ha
  · exact zero_mem _

theorem aux_mem_lem_874 (v : σ) : (X v : MvPolynomial σ (MvPolynomial τ K)) ∈ (auxDef_10656 K wz ws).F
    (ws v) := by
  intro b
  classical
  rw [coeff_X']
  split_ifs with h
  · rw [← h, Finsupp.weight_single, one_smul, sub_self]
    exact (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K wz).one
  · exact zero_mem _

end auxDef_10656

section taylor
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem ring_hom_eq_lem_88 {ι σ : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (x : aux_sym_3628 p ι B)
    (R : AuxStruct4 K dep) : ev K dep (aux_sym_3628.map (C : B →+* MvPolynomial σ B) x) R = C (ev K dep x R) := by
  have h := aux_eq_lem_16167 (IsScalarTower.toAlgHom K B (MvPolynomial σ B)) x R
  rw [IsScalarTower.coe_toAlgHom, algebraMap_eq, IsScalarTower.toAlgHom_apply, algebraMap_eq] at h
  exact h.symm

theorem aux_eq_lem_2413 {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B]
    (I : aux_sym_87 dep) :
    ev K dep (aux_sym_3790 p dep B) (monomial I (1 : K)) = monomial I 1 := by
  have h := aux_eq_lem_5603 (p := p) (K := B) (dep := dep) (monomial I (1 : B))
  simp only [ev, aeval_monomial, map_one, one_mul] at h ⊢
  exact h

theorem ring_hom_coeff_lem {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B]
    (x : aux_sym_3628 p ι B)
    (R : AuxStruct4 K dep) (I : aux_sym_87 dep) :
    (ev K dep (aux_sym_3628.map (C : B →+* AuxStruct4 B dep) x + aux_sym_3790 p dep B) R).coeff I = ev K dep x (D p K I R) := by
  classical
  rw [aux_decl_174 (aux_sym_3628.map C x) (aux_sym_3790 p dep B) R (s := insert I (aux_sym_1175 p dep K R).support)
      (Finset.subset_insert _ _),
    coeff_sum, Finset.sum_eq_single I]
  · rw [ring_hom_eq_lem_88, aux_eq_lem_2413, coeff_C_mul, coeff_monomial, if_pos rfl, mul_one]
  · intro J _ aux_sym_5952
    rw [ring_hom_eq_lem_88, aux_eq_lem_2413, coeff_C_mul, coeff_monomial, if_neg aux_sym_5952, mul_zero]
  · intro h
    exact absurd (Finset.mem_insert_self _ _) h

theorem aux_lem_25494 {ι : Type} {dep : ι → ℕ} {R : Type} [CommRing R] (Φ : aux_sym_6310.aux_sym_6440 (AuxStruct4 R dep))
    {γ : ℤ} (l : ι)
    (m : ℕ) (h : ∀ v : aux_sym_384 dep, v.1.1 = l → X v ∈ Φ.F (γ * (p : ℤ) ^ v.1.2)) :
    aux_sym_6310.aux_sym_3264 Φ γ m (aux_sym_3790 p dep R l) := by
  intro j _
  by_cases hj : j < dep l
  · have hc : (aux_sym_3790 p dep R l).coeff j = X ⟨(l, j), hj⟩ := by simp [aux_sym_3790, hj]
    rw [hc]
    exact h ⟨(l, j), hj⟩ rfl
  · have hc : (aux_sym_3790 p dep R l).coeff j = 0 := by simp [aux_sym_3790, hj]
    rw [hc]
    exact zero_mem _

theorem aux_mem_lem_2644 {ι S : Type} {n : ℕ} [CommRing S] [Algebra K S] (Φ : aux_sym_6310.aux_sym_6440 S)
    (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : aux_sym_3628 p ι S} {γ : ℤ}
    (hz : ∀ l, aux_sym_6310.aux_sym_3264 Φ γ (n - 1) (z l))
    (a : aux_sym_87 fun _ : ι => n) :
    ev K _ z (monomial a (1 : K)) ∈ Φ.F (γ * Finsupp.weight (aux_sym_8158 p) a) := by
  unfold ev
  refine Φ.aeval_of_mvpoly_alg_hom_lem hm hK (fun v => γ * aux_sym_8158 p v) _ _ _
    (fun v _ => hz v.1.1 v.1.2 (Nat.le_sub_one_of_lt v.2)) ?_
  intro b hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb), finsupp_eq_lem_177]

end taylor

end aux_sym_5167.V.AuxNs272.AuxNs5203

end

end

section

noncomputable section
namespace aux_sym_5167.V.AuxNs272
namespace AuxNs4139

open aux_sym_5167.aux_sym_10678.Core (AuxNs4661)

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]

theorem witt_iff_lem_2 {n : ℕ} {a b : WittVector p A} :
    AuxNs4661 n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  constructor
  · intro h
    exact TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]; exact h i i.isLt
  · intro h i hi
    have := congrArg (fun x => TruncatedWittVector.coeff ⟨i, hi⟩ x) h
    simpa only [WittVector.coeff_truncate] using this

theorem eval_of_witt_poly_lem_3 (f : Polynomial (WittVector p A)) {m : ℕ} {a b : WittVector p A} (h : AuxNs4661 m a b) :
    AuxNs4661 m (f.eval a) (f.eval b) := by
  rw [witt_iff_lem_2] at h ⊢
  rw [← Polynomial.eval₂_hom, ← Polynomial.eval₂_hom, h]

theorem witt_lem_62 (j : ℕ) (u w : WittVector p A) :
    (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] (u + w) =
      (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] u +
        (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] w := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
        ih, map_add]

theorem witt_coeff_eq_lem_44 [CharP A p] (j : ℕ) (d : WittVector p A) :
    ((⇑(WittVector.frobenius (p := p) (R := A)))^[j] d).coeff 0 = d.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul,
                   pow_succ]

theorem witt_poly_exists_of_coeff_lem (g : Polynomial (WittVector p A)) (j : ℕ)
    (θ t : WittVector p A)
    (h0 : ∀ i < j, (g.eval θ).coeff i = 0) : ∃ k : WittVector p A,
    g.eval (θ + (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] t) =
      (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] ((g.eval θ).shift j +
        t * (⇑(WittVector.frobenius (p := p) (R := A)))^[j] ((Polynomial.derivative g).eval θ) +
        t * (⇑(WittVector.frobenius (p := p) (R := A)))^[j]
          ((⇑(WittVector.verschiebung (p := p) (R := A)))^[j] t) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[j] k) := by
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion g θ
      ((⇑(WittVector.verschiebung (p := p) (R := A)))^[j] t)
  refine ⟨k, ?_⟩
  rw [hk, witt_lem_62, witt_lem_62,
      ← WittVector.eq_iterate_verschiebung h0,
    ← WittVector.iterate_verschiebung_mul_left, ← WittVector.iterate_verschiebung_mul_left,
    ← WittVector.iterate_verschiebung_mul_left]
  ring

def aux_sym_302 (g : Polynomial (WittVector p A)) (j : ℕ) (θ : WittVector p A) : WittVector p A :=
  θ + (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] (WittVector.teichmuller p
    (-(g.eval θ).coeff j * Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j))

theorem aux_lem_9464 [CharP A p] (g : Polynomial (WittVector p A)) {j : ℕ} (hj : 0 < j)
    {θ : WittVector p A}
    (h0 : AuxNs4661 j (g.eval θ) 0) (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) :
    AuxNs4661 (j + 1) (g.eval (aux_sym_302 g j θ)) 0 ∧ AuxNs4661 j (aux_sym_302 g j θ) θ := by
  have h_step_51736 : ∀ i < j, (g.eval θ).coeff i = 0 := fun i hi => (h0 i hi).trans (by simp)
  obtain ⟨k, hk⟩ := witt_poly_exists_of_coeff_lem g j θ (WittVector.teichmuller p
    (-(g.eval θ).coeff j * Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j)) h_step_51736
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [aux_sym_302, hk, WittVector.zero_coeff]
    rcases Nat.lt_or_ge i j with hij | hij
    · exact WittVector.iterate_verschiebung_coeff_eq_zero _ hij
    · obtain rfl : i = j := by omega
      have hc := WittVector.iterate_verschiebung_coeff (p := p) (R := A) ((g.eval θ).shift i +
        WittVector.teichmuller p (-(g.eval θ).coeff i *
          Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ i) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[i] ((Polynomial.derivative g).eval θ) +
        WittVector.teichmuller p (-(g.eval θ).coeff i *
          Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ i) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[i]
            ((⇑(WittVector.verschiebung (p := p) (R := A)))^[i] (WittVector.teichmuller p
              (-(g.eval θ).coeff i * Ring.inverse
                  (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ i))) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[i] k) i 0
      rw [zero_add] at hc
      rw [hc, WittVector.add_coeff_zero, WittVector.add_coeff_zero, WittVector.mul_coeff_zero,
        WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, WittVector.shift_coeff, add_zero,
        WittVector.teichmuller_coeff_zero, witt_coeff_eq_lem_44,
            witt_coeff_eq_lem_44,
        WittVector.iterate_verschiebung_coeff_eq_zero _ hj,
            zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero),
        mul_zero, zero_mul, add_zero, mul_assoc, ← mul_pow, Ring.inverse_mul_cancel _ hu, one_pow]
      ring
  · have hz : AuxNs4661 j ((⇑(WittVector.verschiebung (p := p) (R := A)))^[j] (WittVector.teichmuller p
        (-(g.eval θ).coeff j * Ring.inverse
            (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j))) 0 :=
      fun i hi => by rw [WittVector.iterate_verschiebung_coeff_eq_zero _ hi, WittVector.zero_coeff]
    rw [witt_iff_lem_2] at hz ⊢
    rw [aux_sym_302, map_add, hz, map_zero, add_zero]

def aux_decl_214 (g : Polynomial (WittVector p A)) (n : ℕ) (θ : WittVector p A) : ℕ → WittVector p A
  | 0 => θ
  | k + 1 => aux_sym_302 g (n + k) (aux_decl_214 g n θ k)

theorem poly_coeff_of_witt_lem [CharP A p] (g : Polynomial (WittVector p A)) {n : ℕ} (hn : 0 < n)
    {θ : WittVector p A}
    (h0 : AuxNs4661 n (g.eval θ) 0) (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) (k : ℕ) :
    AuxNs4661 (n + k) (g.eval (aux_decl_214 g n θ k)) 0 ∧ AuxNs4661 n (aux_decl_214 g n θ k) θ ∧
      ((Polynomial.derivative g).eval (aux_decl_214 g n θ k)).coeff 0 =
          ((Polynomial.derivative g).eval θ).coeff 0 := by
  induction k with
  | zero => exact ⟨h0, fun _ _ => rfl, rfl⟩
  | succ k ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    obtain ⟨s1, s2⟩ := aux_lem_9464 g (j := n + k) (by omega) ih1 (ih3 ▸ hu)
    refine ⟨by rw [← add_assoc]; exact s1, fun i hi => (s2 i (by omega)).trans (ih2 i hi), ?_⟩
    rw [← ih3]
    exact eval_of_witt_poly_lem_3 (Polynomial.derivative g) (fun i hi => s2 i (by omega)) 0 Nat.one_pos

theorem of_witt_poly_lem_2 [CharP A p] (g : Polynomial (WittVector p A)) {n : ℕ} (hn : 0 < n)
    {θ : WittVector p A}
    (h0 : AuxNs4661 n (g.eval θ) 0) (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) {k l : ℕ}
    (aux_sym_8910 : k ≤ l) : AuxNs4661 (n + k) (aux_decl_214 g n θ l) (aux_decl_214 g n θ k) := by
  induction l, aux_sym_8910 using Nat.le_induction with
  | base => exact fun _ _ => rfl
  | succ l aux_sym_8910 ih =>
    have s := (aux_lem_9464 g (j := n + l) (by omega) (poly_coeff_of_witt_lem g hn h0 hu l).1
      ((poly_coeff_of_witt_lem g hn h0 hu l).2.2 ▸ hu)).2
    exact fun i hi => (s i (by omega)).trans (ih i hi)

theorem aux_sym_4325 : aux_sym_5167.V.AuxNs272.AuxNs4139 := by
  intro p _ A _ _ n g θ hn h0 hu
  refine ⟨WittVector.mk p fun i => (aux_decl_214 g n θ (i + 1)).coeff i, ?_, fun i hi => ?_⟩
  · have hθ : ∀ m, AuxNs4661 (m + 1) (WittVector.mk p fun i => (aux_decl_214 g n θ (i + 1)).coeff i)
        (aux_decl_214 g n θ (m + 1)) :=
      fun m i hi => ((of_witt_poly_lem_2 g hn h0 hu (k := i + 1) (l := m + 1) (by omega)) i
          (by omega)).symm
    refine WittVector.ext fun i => ?_
    rw [eval_of_witt_poly_lem_3 g (hθ i) i (Nat.lt_succ_self i), (poly_coeff_of_witt_lem g hn h0 hu (i + 1)).1 i (by omega)]
  · exact (poly_coeff_of_witt_lem g hn h0 hu (i + 1)).2.1 i hi

end AuxNs4139
end aux_sym_5167.V.AuxNs272

end

end

section

noncomputable section
namespace aux_sym_5167.V.AuxNs272
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 AuxNs210 auxDef_132)

theorem aux_lem_30010 : auxDef_950 := by
  intro aux_sym_6476 p _ K ζ _ _ _ n k R hn hR
  obtain ⟨R', aux_sym_8921, -, aux_sym_398⟩ := (aux_sym_6476 p K n).2.2.2.2 k R hn hR
  refine ⟨R', aux_sym_8921, ?_⟩
  let u : aux_sym_3628 p (Option ζ) (AuxNs536 K n (Option ζ)) := aux_sym_3790 p (fun _ : Option ζ => n) K
  let Y : aux_sym_3628 p ζ (AuxNs536 K n (Option ζ)) := fun w => u (some w)
  let x' : aux_sym_3628 p (Option ζ) (AuxNs536 K n (Option ζ)) := fun o => o.elim 1 Y * u none
  have hxn : x' none = u none := one_mul _
  have hu0 : (u none).coeff 0 = X (⟨(none, 0), hn⟩ : aux_sym_384 fun _ : Option ζ => n) := by
    simp [u, aux_sym_3790, WittVector.coeff_mk, hn]
    rfl
  have key : ev K _ x' R' = ((u none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ Y R := by
    letI : Algebra K (FractionRing (AuxNs536 K n (Option ζ))) :=
      ((algebraMap (AuxNs536 K n (Option ζ)) (FractionRing (AuxNs536 K n (Option ζ)))).comp
        (algebraMap K (AuxNs536 K n (Option ζ)))).toAlgebra
    let φ : AuxNs536 K n (Option ζ) →ₐ[K] FractionRing (AuxNs536 K n (Option ζ)) :=
      { algebraMap (AuxNs536 K n (Option ζ)) (FractionRing (AuxNs536 K n (Option ζ))) with commutes' :=
          fun _ => rfl }
    have hφ : Function.Injective φ := fun a b h =>
      IsFractionRing.injective (AuxNs536 K n (Option ζ)) (FractionRing (AuxNs536 K n (Option ζ))) h
    have e0 :
        (aux_sym_3628.map (φ : AuxNs536 K n (Option ζ) →+* FractionRing (AuxNs536 K n (Option ζ))) x' none).coeff 0 =
          φ ((u none).coeff 0) := by
      show (WittVector.map (φ : AuxNs536 K n (Option ζ) →+* FractionRing (AuxNs536 K n (Option ζ)))
          (x' none)).coeff 0 = _
      rw [WittVector.map_coeff, hxn]
      rfl
    have h0 : (aux_sym_3628.map (φ : AuxNs536 K n (Option ζ) →+* FractionRing (AuxNs536 K n (Option ζ))) x' none).coeff
        0 ≠ 0 := by
      rw [e0, hu0]
      exact fun h => X_ne_zero _ (hφ (h.trans (map_zero φ).symm))
    have hx : ∀ w, aux_sym_3628.map (φ : AuxNs536 K n (Option ζ) →+* FractionRing (AuxNs536 K n (Option ζ))) x'
        (some w) =
        aux_sym_3628.map (φ : AuxNs536 K n (Option ζ) →+* FractionRing (AuxNs536 K n (Option ζ))) x' none *
          aux_sym_3628.map (φ : AuxNs536 K n (Option ζ) →+* FractionRing (AuxNs536 K n (Option ζ))) Y w := by
      intro w
      show WittVector.map (φ : AuxNs536 K n (Option ζ) →+* FractionRing (AuxNs536 K n (Option ζ)))
          (Y w * u none) =
        WittVector.map (φ : AuxNs536 K n (Option ζ) →+* FractionRing (AuxNs536 K n (Option ζ))) (x' none) *
          WittVector.map (φ : AuxNs536 K n (Option ζ) →+* FractionRing (AuxNs536 K n (Option ζ))) (Y w)
      rw [hxn, map_mul, mul_comm]
    apply hφ
    rw [aux_eq_lem_16167, aux_sym_398 _ _ _ h0 hx, e0, map_mul, map_pow, map_pow, aux_eq_lem_16167]
  intro S _ _ x y
  let z : aux_sym_3628 p (Option ζ) S := fun o => o.elim x y
  let ψ := ev K (fun _ : Option ζ => n) z
  have hu : ∀ o, WittVector.truncate n (WittVector.map (ψ : AuxNs536 K n (Option ζ) →+* S) (u o)) =
      WittVector.truncate n (z o) :=
    fun o => by exact witt_lem_63 (K := K) (S := S) (dep := fun _ : Option ζ => n) z o
  have h1 := congrArg ψ key
  rw [aux_eq_lem_16167, map_mul, map_pow, map_pow, aux_eq_lem_16167] at h1
  have e1 : ev K _ (aux_sym_3628.map (ψ : AuxNs536 K n (Option ζ) →+* S) x') R' =
      ev K _ (fun o : Option ζ => o.elim 1 y * x) R' := by
    refine congrArg (fun f : AuxNs536 K n (Option ζ) →ₐ[K] S => f R') (aux_eq_lem_8218 fun o => ?_)
    cases o with
    | none =>
      show WittVector.truncate n (WittVector.map (ψ : AuxNs536 K n (Option ζ) →+* S) (x' none)) =
        WittVector.truncate n (1 * x)
      rw [hxn, one_mul]
      exact hu none
    | some w =>
      show WittVector.truncate n (WittVector.map (ψ : AuxNs536 K n (Option ζ) →+* S)
          (u (some w) * u none)) =
        WittVector.truncate n (y w * x)
      rw [map_mul, map_mul, map_mul, hu (some w), hu none]
      rfl
  have e2 : ev K _ (aux_sym_3628.map (ψ : AuxNs536 K n (Option ζ) →+* S) Y) R = ev K _ y R :=
    congrArg (fun f : AuxNs536 K n ζ →ₐ[K] S => f R) (aux_eq_lem_8218 fun w => hu (some w))
  have aux_sym_7858 : ψ ((u none).coeff 0) = x.coeff 0 := by
    rw [hu0]
    exact aux_lem_23598 z _
  rw [e1, e2, aux_sym_7858] at h1
  exact h1

end aux_sym_5167.V.AuxNs272

end

end
