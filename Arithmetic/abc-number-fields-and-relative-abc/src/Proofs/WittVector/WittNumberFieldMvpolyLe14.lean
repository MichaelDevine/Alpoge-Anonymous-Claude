import Proofs.WittVector.WittNumberFieldMvpoly58
import Proofs.MvPolynomial.MvpolySubmodulePrime20
import Proofs.WittVector.WittMvpolySubmodule100

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxStruct12
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

namespace AuxNs4403

variable {ι : Type} [DecidableEq ι] {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

theorem le_of_finset_lem_86 {T T' : Finset ι} (h : T ⊆ T') (l : ι) : aux_sym_5845 T l ≤ aux_sym_5845 T' l := by
  unfold aux_sym_5845
  split_ifs with h1 h2
  exacts [le_rfl, (h2 (h h1)).elim, zero_le_one, le_rfl]

omit [DecidableEq ι] in
theorem aux_le_lem_2374 {dep : ι → ℕ} {y : aux_sym_3628 p ι K} {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l)
    {θ : ℝ} :
    submoduleComapDef dep K y ω θ ≤ submoduleComapDef dep K y ω' θ :=
  fun _ hQ => aux_iff_lem_549.2 fun a ha => lt_of_lt_of_le (aux_iff_lem_549.1 hQ a ha) (aux_lem_31732 h a)

theorem eq_of_finset_coeff_lem [Fintype ι] {dep : ι → ℕ} {y y' : aux_sym_3628 p ι K} {T : Finset ι} {θ : ℝ}
    (h : ∀ l ∈ T, ∀ i < dep l, (y l).coeff i = (y' l).coeff i) :
    submoduleComapDef dep K y (aux_sym_5845 T) θ = submoduleComapDef dep K y' (aux_sym_5845 T) θ := by
  refine eq_of_witt_lem_23 fun l hl => AuxNs5079.witt_coeff_iff_lem_4.2 fun i hi => h l ?_ i hi
  by_contra h'
  exact hl (by simp [aux_sym_5845, h'])

end AuxNs4403

open AuxNs4403 in
theorem aux_lem_24982 : AuxNs4403 := by
  intro ι _ _ p _ dep y y' T T' θ h hT
  rw [eq_of_finset_coeff_lem h]
  exact aux_le_lem_2374 (le_of_finset_lem_86 hT)

end aux_sym_5167.aux_sym_10058.AuxStruct12

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxStruct12
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_10514

namespace AuxNs4340
variable {ι : Type} [Fintype ι] {n : ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype ι] in
theorem eval_lem_31 [DecidableEq ι] {T : Finset ι} {m : ℕ} {σ : Type}
    {u : σ → WittVector p (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n))}
    {γ : ℤ} (hγ : 0 ≤ γ) (hu : ∀ i, aux_sym_6310.aux_sym_3264
        (auxDef_1737 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) n T) γ m (u i))
    {P : MvPolynomial σ (AuxNs265 p)} {e : ℕ} (hP : P.totalDegree ≤ e) :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) n T) (e * γ) m
        (eval₂ (WittVector.map C) u P) := by
  classical
  rw [eval₂_eq]
  refine aux_sym_6310.aux_sym_3264.aux_sym_39 fun a ha => ?_
  have aux_sym_8200 : ∀ s : Finset σ, aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) n T)
      (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using aux_sym_6310.aux_sym_3264.aux_sym_62
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).aux_lem_439 (by push_cast; ring)
  have hc : aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) n T) 0 m
      (WittVector.map C (P.coeff a)) :=
    fun j _ => by
      rw [WittVector.map_coeff, zero_mul]
      exact aux_sym_6310.aux_mem_lem_2219 _ _
  refine (hc.mul (aux_sym_8200 a.support)).mono (AuxNs2270.aux_mono_lem_158 (p := p)) ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

theorem mem_of_mvpoly_lem_71 {κ : Type} [Fintype κ] (ρ : κ → MvPolynomial ι (AuxNs265 p)) {k : ℕ}
    (hρ : ∀ c, (ρ c).totalDegree ≤ k)
    (hn : 0 < n) (B : aux_sym_87 (fun _ : κ => n)) :
    ev (aux_sym_1256.aux_sym_7932 p) (fun _ : κ => n) (wittMvpolyPrimeDef_24 p n ρ) (monomial B 1) ∈
      submoduleDef_45 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) 1 (k * aux_sym_377 p 1 B) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hu : ∀ l : ι, aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p)
      (m + 1) Finset.univ) 1 m
      (aux_sym_3790 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p) l) := fun l => by
    have h := mem_of_finset_lem_39 (p := p) (dep := fun _ : ι => m + 1) (K := aux_sym_1256.aux_sym_7932 p) (n := m + 1)
      Finset.univ l m
    simp only [Finset.mem_univ, ite_true, Nat.sub_self, pow_zero] at h
    exact h
  have hz : ∀ c, aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p) (m + 1) Finset.univ)
      ((k : ℕ) : ℤ) m
      (wittMvpolyPrimeDef_24 p (m + 1) ρ c) := fun c => by
    have h := eval_lem_31 zero_le_one hu (hρ c)
    rw [mul_one] at h
    exact h
  have hA : (monomial B (1 : aux_sym_1256.aux_sym_7932 p)) ∈ submoduleDef_45 p (fun _ : κ => m + 1) (aux_sym_1256.aux_sym_7932 p) 1
      (aux_sym_377 p 1 B) := by
    refine aux_sym_6919.2 fun a ha => ?_
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact AuxNs2270.aux_mem_lem_1242 (fun _ => le_rfl) hz hA

end AuxNs4340

theorem aux_lem_6761 : AuxNs4340 := by
  intro ι κ _ _ n s k p _ ρ pl hn hk hρ
  constructor
  · intro j _
    have h1 : (X (pl j) : MvPolynomial ι (aux_sym_1256.aux_sym_7932 p)).totalDegree ≤ k := by
      rw [totalDegree_X]
      exact hk
    exact aux_mem_lem_1190 (mem_of_mvpoly_lem_29 hn _ h1)
  · intro B
    exact aux_mem_lem_1190 (AuxNs4340.mem_of_mvpoly_lem_71 ρ hρ hn B)

end aux_sym_5167.aux_sym_10058.AuxStruct12

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxStruct12
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_10514
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

namespace AuxNs4579

theorem mem_of_prime_list_lem {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime]
    {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → AuxNs265 p} {q : aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N} (x₀ : aux_sym_7815 (AuxNs4792 ι V))
    (l : List (aux_sym_7815 (AuxNs4792 ι V)))
    (h0 : q ∈ submoduleDef_144 p dep N y x₀) (hl : ∀ w ∈ l, q ∈ submoduleDef_144 p dep N y w) :
        q ∈ submoduleDef_144 p dep N y (aux_sym_7815.listDef_3 x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    show q ∈ submoduleDef_144 p dep N y a ⊓ submoduleDef_144 p dep N y (aux_sym_7815.listDef_3 x₀ l)
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..), ih fun w hw =>
        hl w (List.mem_cons_of_mem _ hw)⟩

variable {ι κ : Type} {m s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem aux_le_lem_5831 : ∀ t : aux_sym_6157 ι κ Unit s, aux_sym_2524 ι κ Unit (m + 1) s t ≤ m + 1 := by
  intro t
  unfold aux_sym_2524
  split <;> omega

theorem aux_lem_9305 [Fintype ι] [Fintype κ] (i : Fin s) (y : aux_sym_3628 p (aux_sym_6157 ι κ Unit s) (aux_sym_1256.aux_sym_7932 p))
    (hy : ∀ l, y (.inr (.inr (.inr (.inl (i, l))))) = y (.inl l)) (l : ι) :
    aux_sym_6310.aux_sym_3264 (ringHomFinsetComapDef (aux_sym_2524 ι κ Unit (m + 1) s) (aux_sym_1256.aux_sym_7932 p) (m + 1) (aux_sym_6772 κ i) y) (-1) m
      (aux_decl_923 (κ := κ) (φ := Unit) (n := m + 1) p i l) := by
  have hm := ring_hom_mem_of_finset_lem (dep := aux_sym_2524 ι κ Unit (m + 1) s) (K := aux_sym_1256.aux_sym_7932 p) (n := m + 1)
      (aux_sym_6772 κ i)
    y (.inl l : aux_sym_6157 ι κ Unit s) (show m < aux_sym_2524 ι κ Unit (m + 1) s (.inl l) from Nat.lt_succ_self m)
  have hc := ring_hom_mem_of_finset_lem (dep := aux_sym_2524 ι κ Unit (m + 1) s) (K := aux_sym_1256.aux_sym_7932 p) (n := m + 1)
      (aux_sym_6772 κ i)
    y (.inr (.inr (.inr (.inl (i, l)))) : aux_sym_6157 ι κ Unit s)
    (show m < aux_sym_2524 ι κ Unit (m + 1) s (.inr (.inr (.inr (.inl (i, l))))) from Nat.lt_succ_self m)
  simp only [WittMvpolyNs20.aux_mem_lem_891, WittMvpolyNs20.aux_mem_lem_636, ↓reduceIte] at hm hc
  have e1 : -(p : ℤ) ^ (m + 1 - aux_sym_2524 ι κ Unit (m + 1) s (.inl l)) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  have e2 : -(p : ℤ) ^ (m + 1 - aux_sym_2524 ι κ Unit (m + 1) s (.inr (.inr (.inr (.inl (i, l)))))) =
      -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  rw [e1] at hm
  rw [e2] at hc
  have key : aux_decl_923 (κ := κ) (φ := Unit) (n := m + 1) p i l =
      (aux_sym_3790 p (aux_sym_2524 ι κ Unit (m + 1) s) (aux_sym_1256.aux_sym_7932 p) (.inl l) -
          aux_sym_3628.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ Unit (m + 1) s)) y (.inl l)) -
        (aux_sym_3790 p (aux_sym_2524 ι κ Unit (m + 1) s) (aux_sym_1256.aux_sym_7932 p) (.inr (.inr (.inr (.inl (i, l))))) -
          aux_sym_3628.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ Unit (m + 1) s)) y
            (.inr (.inr (.inr (.inl (i, l)))))) := by
    simp only [aux_decl_923, auxDef_9561, aux_sym_3628.map, hy]
    abel
  rw [key]
  exact WittMvpolyNs20.of_witt_lem_46 hm hc

theorem of_mvpoly_lem_281 [Fintype ι] [Fintype κ] (n : ℕ) (z : ι → AuxNs265 p)
    (ρ : κ → MvPolynomial ι (AuxNs265 p)) (pl : ℕ → ι) (i : Fin s)
    (g : ι → Fin (aux_sym_1120 ι n s k + 1)) (l : ι) :
    mvpolyDef_76 (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) =
      mvpolyDef_76 (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) (.inl l) := by
  simp [mvpolyDef_76, aux_sym_3628.aux_decl_111, aux_sym_7958, aux_sym_2524]

end AuxNs4579

end aux_sym_5167.aux_sym_10058.AuxStruct12

end

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxStruct12
open MvPolynomial NumberField aux_sym_349

namespace AuxNs4549

variable {F : Type} [Field F] [NumberField F]

theorem exp_le_lem_292 {Q : ℕ} {J : ℝ} {c : 𝓞 F} (hQ : 0 < Q) (h : (Q : ℝ) * aux_sym_2211 c ≤ J) :
    house (c : F) ≤ Real.exp (J / Q) := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h1 : aux_sym_2211 c ≤ J / Q := by
    rw [le_div_iff₀ hQ']
    linarith [mul_comm (Q : ℝ) (aux_sym_2211 c)]
  have h2 : (0 : ℝ) < max 1 (house (c : F)) := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc house (c : F) ≤ max 1 (house (c : F)) := le_max_right _ _
    _ = Real.exp (aux_sym_2211 c) := (Real.exp_log h2).symm
    _ ≤ Real.exp (J / Q) := Real.exp_le_exp.mpr h1

theorem aux_lem_18637 (n : ℕ) : house (n : F) = n := by
  have h := house_intCast (K := F) (n : ℤ)
  rw [Int.cast_natCast] at h
  rw [h]
  simp

theorem aux_le_lem_8643 {R ι : Type} [CommSemiring R] [Fintype ι] {k : ℕ} (ρ : MvPolynomial ι R)
    (hι : Fintype.card ι ≤ k) (hsum : ∀ d ∈ ρ.support, ∑ i, d i ≤ k) : ρ.support.card ≤
        (k + 1) ^ k := by
  classical
  calc ρ.support.card ≤ (Fintype.piFinset fun _ : ι => Finset.range (k + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun d : ι →₀ ℕ => (⇑d : ι → ℕ))
        · intro d hd
          simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range] at hd ⊢
          intro i
          have h1 : d i ≤ ∑ j, d j := Finset.single_le_sum (fun j _ => Nat.zero_le (d j))
              (Finset.mem_univ i)
          have h2 := hsum d hd
          omega
        · intro a _ b _ h
          exact DFunLike.coe_injective h
    _ = (k + 1) ^ Fintype.card ι := by simp [Fintype.card_piFinset]
    _ ≤ (k + 1) ^ k := Nat.pow_le_pow_right (by omega) hι

end AuxNs4549

open AuxNs4549 in
theorem aux_lem_12904 : AuxNs4549 := by
  intro F _ _ ι _ k Q B J ρ x hι hQ hx hS
  obtain ⟨aux_sym_8921, hc⟩ := hS
  have aux_sym_5952 : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) (aux_sym_349.aux_le_lem_8466 _)) (hc 0)
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hsum : ∀ d ∈ ρ.support, ∑ i, d i ≤ k := fun d hd => by
    have h := le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    omega
  have hmono : ∀ d ∈ ρ.support, ((∏ i, x i ^ d i : ℕ) : ℝ) ≤ ((B : ℝ) + 1) ^ k := by
    intro d hd
    push_cast
    calc ∏ i, ((x i : ℝ)) ^ (d i) ≤ ∏ i, ((B : ℝ) + 1) ^ (d i) := by
          gcongr with i
          have h' : ((x i : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hx i
          linarith
      _ = ((B : ℝ) + 1) ^ (∑ i, d i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ ((B : ℝ) + 1) ^ k := pow_le_pow_right₀ (by linarith) (hsum d hd)
  have hcard := aux_le_lem_8643 ρ hι hsum
  have aux_sym_6589 : house ((eval (fun m => (x m : 𝓞 F)) ρ : 𝓞 F) : F) ≤
      ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) := by
    have he : ((eval (fun m => (x m : 𝓞 F)) ρ : 𝓞 F) : F) =
        ∑ d ∈ ρ.support, ((ρ.coeff d : 𝓞 F) : F) * (((∏ i, x i ^ d i : ℕ) : F)) := by
      rw [eval_eq']
      push_cast
      rfl
    rw [he]
    calc house (∑ d ∈ ρ.support, ((ρ.coeff d : 𝓞 F) : F) * (((∏ i, x i ^ d i : ℕ) : F)))
        ≤ ∑ d ∈ ρ.support, house (((ρ.coeff d : 𝓞 F) : F) * (((∏ i, x i ^ d i : ℕ) : F))) :=
          house_sum_le_sum_house _ _
      _ ≤ ∑ d ∈ ρ.support, Real.exp (J / Q) * ((B : ℝ) + 1) ^ k := by
          apply Finset.sum_le_sum
          intro d hd
          refine (house_mul_le _ _).trans ?_
          rw [aux_lem_18637]
          exact mul_le_mul (exp_le_lem_292 hQ (hc d)) (hmono d hd) (Nat.cast_nonneg _)
              (Real.exp_pos _).le
      _ = (ρ.support.card : ℝ) * (Real.exp (J / Q) * ((B : ℝ) + 1) ^ k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((k : ℝ) + 1) ^ k * (Real.exp (J / Q) * ((B : ℝ) + 1) ^ k) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hcard
      _ = ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) := by ring
  have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ k := one_le_pow₀ (by linarith)
  have h2 : (1 : ℝ) ≤ ((B : ℝ) + 1) ^ k := one_le_pow₀ (by linarith)
  have h3 : (1 : ℝ) ≤ Real.exp (J / Q) := Real.one_le_exp (div_nonneg aux_sym_5952 (Nat.cast_nonneg Q))
  have hM1 : 1 ≤ ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  have aux_sym_5417 : aux_sym_2211 (eval (fun m => (x m : 𝓞 F)) ρ) ≤
      Real.log (((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q)) := by
    unfold aux_sym_2211
    exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hM1 aux_sym_6589)
  have n1 : ((k : ℝ) + 1) ^ k ≠ 0 := by positivity
  have aux_sym_6544 : ((B : ℝ) + 1) ^ k ≠ 0 := by positivity
  have h_step_46777 : ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k ≠ 0 := mul_ne_zero n1 aux_sym_6544
  have aux_sym_1186 : Real.exp (J / Q) ≠ 0 := (Real.exp_pos _).ne'
  rw [Real.log_mul h_step_46777 aux_sym_1186, Real.log_mul n1 aux_sym_6544, Real.log_pow, Real.log_pow, Real.log_exp] at aux_sym_5417
  have aux_sym_9071 : ((B : ℝ) + 2) ≠ 0 := by positivity
  have aux_sym_9878 : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [Real.log_mul aux_sym_9071 aux_sym_9878]
  have la : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith)
  have lb : 0 ≤ Real.log ((B : ℝ) + 1) := Real.log_nonneg (by linarith)
  have lc : Real.log ((B : ℝ) + 1) ≤ Real.log ((B : ℝ) + 2) :=
      Real.log_le_log (by linarith) (by linarith)
  nlinarith [mul_nonneg aux_sym_6142 (sub_nonneg.2 lc), la, lb, lc]

end aux_sym_5167.aux_sym_10058.AuxStruct12

end

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxStruct12
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_10514

namespace AuxNs3585

theorem sum_prod_eq_lem_24 {ι R : Type} [Fintype ι] [CommMonoid R] (q : R) (e d : ι → ℕ)
    (x : ι → R)
    (D : ℕ) (hD : ∑ i, e i * d i ≤ D) :
    q ^ D * ∏ i, x i ^ d i = q ^ (D - ∑ i, e i * d i) * ∏ i, (q ^ e i * x i) ^ d i := by
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hD]

theorem aux_lem_8673 {p : ℕ} [Fact p.Prime] {q : ℕ} (hq : q.Prime) (hpq : p ≠ q) :
    IsUnit (q : AuxNs265 p) := by
  have : CharP (aux_sym_1256.aux_sym_7932 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (aux_sym_1256.aux_sym_7932 p)).injective p
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have h0 : (q : AuxNs265 p).coeff 0 = (q : aux_sym_1256.aux_sym_7932 p) :=
    map_natCast (WittVector.constantCoeff (p := p) (R := aux_sym_1256.aux_sym_7932 p)) q
  rw [h0, Ne, CharP.cast_eq_zero_iff (aux_sym_1256.aux_sym_7932 p) p]
  exact fun h => hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out) hq).mp h)

theorem witt_of_prime_lem_3 {p : ℕ} [Fact p.Prime] (q a m : ℕ) (x : AuxNs265 p) :
    (q : AuxNs265 p) ^ a * (⇑(WittVector.frobenius (p := p) (R := aux_sym_1256.aux_sym_7932 p)))^[m] x =
      (⇑(WittVector.frobenius (p := p) (R := aux_sym_1256.aux_sym_7932 p)))^[m] ((q : AuxNs265 p) ^ a * x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, map_mul,
                   map_pow, map_natCast]

theorem eval_of_mvpoly_ring_hom_lem {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] {p : ℕ}
    [Fact p.Prime]
    (σ : 𝓞 F →+* AuxNs265 p) (q : ℕ) (hq : IsUnit (q : AuxNs265 p)) (aux_sym_2439 : (q : F) ≠ 0) (y : ι → 𝓞 F)
    (e : ι → ℕ)
    (z : ι → AuxNs265 p) (P : MvPolynomial ι (𝓞 F))
    (hP : aeval (fun l => (y l : F) / (q : F) ^ e l) P = 0)
    (hz : ∀ l, (q : AuxNs265 p) ^ e l * z l = σ (y l)) : eval z (MvPolynomial.map σ P) = 0 := by
  have hW : ∀ d ∈ P.support, ∑ i, e i * d i ≤ P.support.sup fun d => ∑ i, e i * d i :=
    fun d hd => Finset.le_sup (f := fun d : ι →₀ ℕ => ∑ i, e i * d i) hd
  set D : ℕ := P.support.sup fun d => ∑ i, e i * d i with h_step_7547
  set N : 𝓞 F := ∑ d ∈ P.support, P.coeff d *
      ((q : 𝓞 F) ^ (D - ∑ i, e i * d i) * ∏ i, y i ^ d i) with h_step_50861
  have hN : N = 0 := by
    have h1 : algebraMap (𝓞 F) F N = (q : F) ^ D * aeval
        (fun l => (y l : F) / (q : F) ^ e l) P := by
      rw [aeval_def, eval₂_eq', Finset.mul_sum, h_step_50861, map_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [mul_left_comm ((q : F) ^ D), sum_prod_eq_lem_24 (q : F) e d _ D (hW d hd)]
      have hy : ∀ i, (q : F) ^ e i * ((y i : F) / (q : F) ^ e i) = y i :=
        fun i => mul_div_cancel₀ _ (pow_ne_zero _ aux_sym_2439)
      simp only [hy, map_mul, map_pow, map_natCast, map_prod, RingOfIntegers.coe_eq_algebraMap]
    have h2 : algebraMap (𝓞 F) F N = 0 := by rw [h1, hP, mul_zero]
    exact RingOfIntegers.coe_eq_zero_iff.mp h2
  have hσ : (q : AuxNs265 p) ^ D * eval z (MvPolynomial.map σ P) = σ N := by
    rw [eval_map, eval₂_eq', Finset.mul_sum, h_step_50861, map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [mul_left_comm ((q : AuxNs265 p) ^ D), sum_prod_eq_lem_24 (q : AuxNs265 p) e d z D (hW d hd)]
    simp only [hz, map_mul, map_pow, map_natCast, map_prod]
  rw [hN, map_zero] at hσ
  exact ((hq.pow D).mul_right_eq_zero).mp hσ

theorem mvpoly_eval_eq_of_ring_hom_lem_12 {R S ι : Type} [CommRing R] [CommRing S] (σ : R →+* S) (g : ι → ℕ)
    (P : MvPolynomial ι R) :
    eval (fun m => (g m : S)) (MvPolynomial.map σ P) = σ (eval (fun m => (g m : R)) P) := by
  rw [eval_map]
  have h := eval₂_comp_left σ (RingHom.id R) (fun m => (g m : R)) P
  simp only [RingHom.comp_id, Function.comp_def, map_natCast] at h
  exact h.symm

end AuxNs3585

open AuxNs3585 in
theorem aux_lem_27907 : AuxNs3585 := by
  intro F _ _ ι κ _ _ n s k p _ σ q pl y e ρ z hq hpq hρ hz
  have aux_sym_2439 : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  refine ⟨fun v l => ?_, fun c => eval_of_mvpoly_ring_hom_lem σ q (aux_lem_8673 hq hpq) aux_sym_2439 y e z (ρ c)
      (hρ c) hz⟩
  rw [mvpolyDef_76, aux_sym_3628.aux_decl_111, witt_of_prime_lem_3]
  congr 1
  rcases v with _ | i | ⟨i, g⟩
  · simp [aux_sym_7958, mvpolyEvalDef_50, auxDef_2857]
  · rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact hz m
    · simp [aux_sym_7958, mvpolyEvalDef_50, auxDef_2857]
    · exact hz _
    · simp only [aux_sym_7958, mvpolyEvalDef_50, auxDef_2857]
      split_ifs
      · exact hz m
      · simp
    · simp [aux_sym_7958, mvpolyEvalDef_50, auxDef_2857]
  · simp only [auxDef_2857, pow_zero, one_mul]
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _ <;>
      simp [aux_sym_7958, mvpolyEvalDef_50, apply_ite σ, -eval_map, mvpoly_eval_eq_of_ring_hom_lem_12]

end aux_sym_5167.aux_sym_10058.AuxStruct12

end

end
