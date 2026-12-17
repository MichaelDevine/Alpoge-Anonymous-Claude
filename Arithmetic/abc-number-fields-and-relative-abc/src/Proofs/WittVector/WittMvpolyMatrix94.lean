import Proofs.WittVector.WittMvpolyMatrix95
import Proofs.WittVector.WittMvpolyPolyEq18
import Proofs.WittVector.WittMvpolyPoly12

section

noncomputable section
namespace aux_sym_5167.AuxNs477.AuxNs306
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

def AuxNs3732 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ) (S : Type) [CommRing S] [Algebra K S]
    (φ : AuxStruct4 K (auxDef_2553 3 (m + 1)) →ₐ[K] S) (θ : WittVector p K) (e : ℕ),
    aux_sym_3628.map (φ : AuxStruct4 K (auxDef_2553 3 (m + 1)) →+* S) (auxDef_10120 p K m θ e) =
      aux_sym_6310.aux_sym_47 (matrixDef_263 θ)
        ![aux_sym_3628.map (φ : AuxStruct4 K (auxDef_2553 3 (m + 1)) →+* S) (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K) 1 ^ e *
            aux_sym_3628.map (φ : AuxStruct4 K (auxDef_2553 3 (m + 1)) →+* S) (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K) 2,
          aux_sym_3628.map (φ : AuxStruct4 K (auxDef_2553 3 (m + 1)) →+* S) (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K) 0]

def AuxNs2121 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Infinite K] (m q : ℕ)
    (θ : Fin q → WittVector p K) (μ₁ μ₂ T : ℕ) (Q : AuxStruct4 K (auxDef_2553 2 (m + 1))),
    aux_sym_6310.AuxNs27 (fun v => matrixDef_263 (θ v)) m μ₁ μ₂ T (rename (fun v : aux_sym_384 (auxDef_2553 2 (m + 1)) => v.1) Q) →
    ∀ (v : Fin q) (e : ℕ), ¬ p ∣ e → ∀ (I : aux_sym_87 (auxDef_2553 2 (m + 1))) (a : aux_sym_87 (auxDef_2553 3 (m + 1))),
      a ∈ (ev K _ (auxDef_10120 p K m (θ v) e) (D p K I Q)).support →
      μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * AuxNs2445.wt p I ≤ a (aux_decl_227 m)

def primeFinsuppDef : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (a : aux_sym_87 (auxDef_2553 2 (m + 1))),
    aux_sym_377 p 1 a = (Finsupp.weight (aux_sym_6310.auxDef_11020 p) (a.mapDomain fun v : aux_sym_384 (auxDef_2553 2 (m + 1)) => v.1) :
            ℝ) / (p : ℝ) ^ m

def auxDef_2336 : Prop := ∀ q c m l : ℕ, wittMatrixPrimeDef_2 2 q c m l → primeDef_120 q (c + 2) m l

end aux_sym_5167.AuxNs477.AuxNs306

end

end

section

noncomputable section
namespace aux_sym_5167.AuxNs477.AuxNs306
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

def AuxNs3669 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (r : ℕ)
      (l T s : ℝ)
    (P : AuxStruct4 K (auxDef_2553 2 (m + 1))) (I : aux_sym_87 (auxDef_2553 2 (m + 1))),
    P ∈ wittSubmoduleIInfDef p K m θ r l T s → 2 * (m + 1) * aux_sym_377 p 1 I ≤ T →
        D p K I P ∈ wittSubmoduleIInfDef p K m θ r l T (s + 1)

def AuxNs1871 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (r : ℕ)
      (l T s : ℝ)
    (P : AuxStruct4 K (auxDef_2553 2 (m + 1))), P ∈ wittSubmoduleIInfDef p K m θ r l T s → P ≠ 0 →
    ∃ (P₁ : AuxStruct4 K (auxDef_2553 2 (m + 1))) (γ : ℝ), P₁ ≠ 0 ∧ P₁ ∈ wittSubmoduleIInfDef p K m θ r l T s ∧
        P₁ ∈ submoduleDef_85 p _ K 1 γ

def AuxNs6107 : Prop :=
  ∀ q s m l κ : ℕ, primeDef_120 q s m l → mvpolyPrimeDef_10 m (2 * (8 * (m + 1) ^ 2 * (l + s))) κ →
    wittMvpolyPrimeDef_10 q (s + 1) l m κ

end aux_sym_5167.AuxNs477.AuxNs306

end

end

section

namespace aux_sym_5167.AuxNs477.AuxNs306

theorem aux_lem_5523 (hA : auxDef_2336) (hC : AuxNs6107)
    (h_step_32164 : ∀ q l : ℕ, wittMatrixPrimeDef_2 2 q (auxDef_8804 q) (auxDef_9730 q l) l)
    (h_step_36959 : ∀ m N : ℕ, 2 * m + 3 ≤ N → mvpolyPrimeDef_10 m N ((N + 1) ^ (4 * m + 2))) (q : ℕ) :
    auxDef_4770 q (auxDef_10092 q) (auxDef_9730 q) (auxDef_3121 q) := fun l =>
  hC q (auxDef_8804 q + 2) (auxDef_9730 q l) l (auxDef_3121 q l)
      (hA q (auxDef_8804 q) (auxDef_9730 q l) l (h_step_32164 q l))
    (h_step_36959 _ _ (by nlinarith [Nat.zero_le ((auxDef_9730 q l + 1) ^ 2 * (l + auxDef_8804 q))]))

end aux_sym_5167.AuxNs477.AuxNs306

end

section

noncomputable section
namespace aux_sym_5167.AuxNs477.AuxNs306
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

namespace AuxNs3732

theorem witt_mvpoly_of_prime_lem {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {σ : Type} {S : Type} [CommRing S]
    [Algebra K S]
    (φ : MvPolynomial σ K →ₐ[K] S) (θ : WittVector p K) :
    WittVector.map (φ : MvPolynomial σ K →+* S) (WittVector.map (C : K →+* MvPolynomial σ K) θ) =
      WittVector.map (algebraMap K S) θ := by
  ext n
  simp only [WittVector.map_coeff, RingHom.coe_coe]
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]

end AuxNs3732

theorem aux_lem_19734 : AuxNs3732 := by
  intro p _ K _ m S _ _ φ θ e
  funext i
  fin_cases i
  · simp [auxDef_10120, matrixDef_263, aux_sym_6310.aux_sym_47, aux_sym_6310.aux_sym_2745, Matrix.mulVec, dotProduct, aux_sym_3628.map,
        Fin.sum_univ_two]
  · simp [auxDef_10120, matrixDef_263, aux_sym_6310.aux_sym_47, aux_sym_6310.aux_sym_2745, Matrix.mulVec, dotProduct, aux_sym_3628.map,
        Fin.sum_univ_two,
      AuxNs3732.witt_mvpoly_of_prime_lem]
    ring

end aux_sym_5167.AuxNs477.AuxNs306

end

end

section

noncomputable section
namespace aux_sym_5167.AuxNs477.AuxNs306
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

namespace AuxNs2121

theorem aux_eq_lem_6443 {A : Type} [CommRing A] (θ : A) :
    matrixDef_263 θ * !![-θ, 1; 1, 0] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixDef_263]

end AuxNs2121

theorem aux_lem_15730 (hF : AuxNs3732) : AuxNs2121 := by
  intro p _ K _ _ _ m q θ μ₁ μ₂ T Q hP v e he I a ha
  have : Infinite (AuxNs2445.aux_sym_5591 K m) :=
    Infinite.of_injective _ (algebraMap K (AuxNs2445.aux_sym_5591 K m)).injective
  refine AuxNs2445.le_of_poly_lem_26 ?_ ha
  have aux_sym_8036 : ∀ l : Fin 3, l ≠ 1 → (⟨(l, 0), Nat.succ_pos m⟩ : aux_sym_384 (auxDef_2553 3 (m + 1))) ≠ aux_decl_227 m :=
    fun l hl h => hl (congrArg (fun w : aux_sym_384 (auxDef_2553 3 (m + 1)) => w.1.1) h)
  rw [aux_eq_lem_16167, hF p K m _ (AuxNs2445.polyAlgHomDef_6 K m) (θ v) e]
  refine AuxNs2445.poly_of_witt_matrix_lem hP v (AuxNs2121.aux_eq_lem_6443 (θ v)) he ?_ ?_ ?_ I
  · rw [AuxNs2445.coeff_eq_of_ring_hom_lem_2]; exact AuxNs2445.poly_eq_lem_18
  · rw [AuxNs2445.coeff_eq_of_ring_hom_lem_2]; exact AuxNs2445.eval_ne_zero_lem_18 (aux_sym_8036 2 (by decide))
  · rw [AuxNs2445.coeff_eq_of_ring_hom_lem_2]; exact AuxNs2445.eval_ne_zero_lem_18 (aux_sym_8036 0 (by decide))

end aux_sym_5167.AuxNs477.AuxNs306

end

end

section

noncomputable section
namespace aux_sym_5167.AuxNs477.AuxNs306
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

theorem aux_lem_33121 : primeFinsuppDef := by
  intro p _ m a
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  simp only [aux_sym_377, aux_sym_3308, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [aux_sym_6310.auxDef_11020, smul_eq_mul, nsmul_eq_mul, Pi.one_apply, Nat.cast_mul, Nat.cast_pow,
      pow_succ]
  field_simp

end aux_sym_5167.AuxNs477.AuxNs306

end

end

section

noncomputable section
namespace aux_sym_5167.AuxNs477.AuxNs306
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

theorem aux_lem_32648 (hL : AuxNs2121) (hD : primeFinsuppDef) : auxDef_2336 := by
  intro q c m l hc p _ K _ _ _ θ r T hr hT
  obtain ⟨P, hP⟩ := hc p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K (fun v => matrixDef_263 (θ v))
  obtain ⟨Q, rfl⟩ := AuxNs2445.aux_lem_1187 hP.supp
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have aux_sym_4786 : (0 : ℝ) ≤ T * (p : ℝ) ^ m := by positivity
  refine ⟨Q, fun h => hP.ne (by rw [h, map_zero]), ?_⟩
  simp only [wittSubmoduleIInfDef, Submodule.mem_inf, Submodule.mem_iInf]
  refine ⟨aux_sym_6919.2 fun a ha => ?_, fun v e he aux_sym_3326 => ?_⟩
  · have hinj : Function.Injective fun v : aux_sym_384 (auxDef_2553 2 (m + 1)) => v.1 := Subtype.val_injective
    have h := hP.deg _ (by rw [support_rename_of_injective hinj]; exact
                             Finset.mem_image_of_mem _ ha)
    rw [hD, div_le_iff₀ hq]
    refine (Nat.cast_le.2 h).trans ?_
    push_cast
    nlinarith
  · simp only [wittSubmoduleComapDef, Submodule.mem_iInf, Submodule.mem_comap]
    intro I
    refine (mem_restrictSupport_iff K).2 fun a ha => ?_
    have h := hL p K m q θ _ _ _ Q hP v e (Nat.not_dvd_of_pos_of_lt he (aux_sym_3326.trans_lt hr)) I a ha
    rw [tsub_le_iff_right, tsub_le_iff_right] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    have hce : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg aux_sym_4786 (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    change (_ : ℝ) ≤ _
    rw [AuxNs2445.aux_eq_lem_14175, le_div_iff₀ hq, sub_mul, mul_assoc _ (_ / _),
        div_mul_cancel₀ _ hq.ne']
    push_cast
    nlinarith

end aux_sym_5167.AuxNs477.AuxNs306

end

end

section

noncomputable section
namespace aux_sym_5167.AuxNs477.AuxNs306
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

namespace AuxNs3669

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

theorem mem_of_witt_lem_14 {θ : WittVector p K} {e : ℕ} {g : ℝ} {P : AuxStruct4 K (auxDef_2553 2 (m + 1))}
    (h : P ∈ wittSubmoduleComapDef p K m θ e g) (I : aux_sym_87 (auxDef_2553 2 (m + 1))) :
    D p K I P ∈ wittSubmoduleComapDef p K m θ e (g - (e + m + 1) * aux_sym_377 p 1 I) := by
  simp only [wittSubmoduleComapDef, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp,
      Function.comp_apply,
    AlgHom.toLinearMap_apply] at h ⊢
  intro J
  rw [← Module.End.mul_apply, coeff_sum_mem_lem_7, LinearMap.sum_apply, map_sum]
  refine Submodule.sum_mem _ fun L hL => ?_
  rw [LinearMap.smul_apply, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have aux_sym_8921 : aux_sym_377 p 1 L = aux_sym_377 p 1 J + aux_sym_377 p 1 I := by
    have h_step_50472 : aux_sym_8248 p L = aux_sym_8248 p J + aux_sym_8248 p I := by simpa using hL
    simp only [sum_eq_lem_677, h_step_50472, Pi.add_apply, Nat.cast_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hL' := h L
  rw [submoduleDef_121, mem_restrictSupport_iff] at hL' ⊢
  intro a ha
  refine le_trans (le_of_eq ?_) (Set.mem_ofPred_eq ▸ hL' ha)
  rw [aux_sym_8921]; ring

end AuxNs3669

open AuxNs3669 in
theorem aux_lem_32269 : AuxNs3669 := by
  intro p _ K _ m q θ r l T s P I hP hI
  have hI0 : 0 ≤ aux_sym_377 p 1 I := aux_le_lem_931 (fun _ => zero_le_one) I
  have hT : 0 ≤ T := le_trans (by positivity) hI
  simp only [wittSubmoduleIInfDef, Submodule.mem_inf, Submodule.mem_iInf] at hP ⊢
  obtain ⟨hd, aux_sym_6589⟩ := hP
  refine ⟨?_, fun v e he aux_sym_3326 => ?_⟩
  · have h := aux_mem_lem_2196 I hd
    rw [aux_sym_6919] at h ⊢
    intro a ha
    refine (h a ha).trans ?_
    nlinarith
  · have h := mem_of_witt_lem_14 (aux_sym_6589 v e he aux_sym_3326) I
    simp only [wittSubmoduleComapDef, Submodule.mem_iInf, Submodule.mem_comap] at h ⊢
    intro J
    have aux_sym_5952 := h J
    rw [submoduleDef_121, mem_restrictSupport_iff] at aux_sym_5952 ⊢
    intro a ha
    refine le_trans ?_ (Set.mem_ofPred_eq ▸ aux_sym_5952 ha)
    have aux_sym_7719 : (1 : ℝ) ≤ e := by exact_mod_cast he
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (e : ℝ) + m + 1 ≤ 2 * (m + 1) * e := by nlinarith
    have h2 : ((e : ℝ) + m + 1) * aux_sym_377 p 1 I ≤ 2 * (m + 1) * e * aux_sym_377 p 1 I :=
        mul_le_mul_of_nonneg_right h1 hI0
    have h3 : 2 * (m + 1) * aux_sym_377 p 1 I * e ≤ T * e := mul_le_mul_of_nonneg_right hI (by linarith)
    nlinarith

end aux_sym_5167.AuxNs477.AuxNs306

end

end

section

noncomputable section
namespace aux_sym_5167.AuxNs477.AuxNs306
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

namespace AuxNs6107

theorem aux_le_lem_47 {m : ℕ} {x : ℝ} (hx : x ≤ 2 * (2 * (m : ℝ)) + 1 + 2) :
    2 * ((m : ℝ) + 1) * x ≤ 8 * ((m : ℝ) + 1) ^ 2 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ 2 * ((m : ℝ) + 1))
  nlinarith

end AuxNs6107

theorem aux_lem_4000 : ∀ (_ : AuxNs3669) (_ : AuxNs1871), AuxNs6107 := by
  intro hD hI q s m l κ hm hκ p _ K _ _ _ θ r _ hr hp
  obtain ⟨P, hP0, hP⟩ := hm p K θ r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := hI p K m q θ r _ _ _ P hP hP0
  have h_step_3007 : γ ≤ (2 * (8 * (m + 1) ^ 2 * (l + s)) : ℕ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := aux_sym_6919.1 (Submodule.mem_inf.1 h1).1 a ha
    rw [aux_iff_lem_956.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  obtain ⟨h, δ, aux_sym_8602, hh, hδ, h_step_3346⟩ := hκ p hp K P₁ γ h0 hγ h_step_3007
  refine ⟨h, δ, aux_sym_8602, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (submodule_le_lem_8 hγ (mem_of_mvpoly_lem_114 (fun _ => Nat.succ_pos m) hh) h_step_3346)
  rintro _ ⟨I, hIc, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have h_step_26455 := hD p K m q θ r _ _ _ P₁ I h1 (by
    push_cast at hIc ⊢
    exact AuxNs6107.aux_le_lem_47 hIc)
  simpa using h_step_26455

end aux_sym_5167.AuxNs477.AuxNs306

end

end

section

namespace aux_sym_5167.AuxNs477.AuxNs306

def AuxNs2702 : Prop :=
  ∀ q : ℕ, 8 * (q + 1) * 2 ≤ 2 ^ auxDef_716 q ∧ 8 * (q + 1) * 2 * 2 ^ 2 * 2 ^ ((auxDef_716 q + 1) * 2) ≤
      2 ^ auxDef_7654 q

end aux_sym_5167.AuxNs477.AuxNs306

end

section

namespace aux_sym_5167.AuxNs477.AuxNs306

namespace AuxNs2702

theorem aux_le_lem_286 (q : ℕ) : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self

end AuxNs2702

theorem aux_lem_17149 : AuxNs2702 := by
  intro q
  have h := AuxNs2702.aux_le_lem_286 q
  unfold auxDef_716 auxDef_7654
  constructor
  · calc 8 * (q + 1) * 2 = 16 * (q + 1) := by ring
      _ ≤ 16 * 2 ^ q := Nat.mul_le_mul_left 16 h
      _ = 2 ^ (q + 4) := by ring
  · calc 8 * (q + 1) * 2 * 2 ^ 2 * 2 ^ ((q + 4 + 1) * 2) = (q + 1) * 2 ^ (2 * q + 16) := by ring
      _ ≤ 2 ^ q * 2 ^ (2 * q + 16) := Nat.mul_le_mul_right _ h
      _ = 2 ^ (3 * q + 16) := by ring

end aux_sym_5167.AuxNs477.AuxNs306

end
