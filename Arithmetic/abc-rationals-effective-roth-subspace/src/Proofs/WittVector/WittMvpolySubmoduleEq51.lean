import Proofs.MvPolynomial.MvpolySubmoduleAlgHom14
import Proofs.WittVector.WittMvpolyRingHom3
import Proofs.Finset.FinsetSumLe28

section

noncomputable section
namespace aux_sym_4781.aux_sym_319
open scoped BigOperators
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.AuxNs4096 (aux_sym_7815)

private theorem finsupp_eq_lem_23 {σ : Type} (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
  rw [← aux_sym_6310.finsupp_eq_lem_164]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]

private theorem finsupp_eq_lem_65 {σ : Type} (c : ℤ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * (w v : ℤ)) a = c * (Finsupp.weight w a : ℤ) := by
  rw [← aux_sym_6310.finsupp_eq_lem_164]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]

private theorem mem_of_mvpoly_lem_45 {σ K : Type} [CommRing K] (w : σ → ℕ) (P : MvPolynomial σ K) :
    P ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K fun v => -(w v : ℤ)).F 0 :=
  aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.2 fun a _ => by rw [finsupp_eq_lem_23]; exact neg_nonpos.2 (Int.natCast_nonneg _)

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem aux_eq_lem_6948 (ω₁ ω₂ : ι → ℝ) (a : aux_sym_87 dep) :
    aux_sym_377 p (fun l => ω₁ l + ω₂ l) a = aux_sym_377 p ω₁ a + aux_sym_377 p ω₂ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [aux_sym_377]
  | add a b ha hb => rw [aux_lem_25787, aux_lem_25787, aux_lem_25787, ha, hb]; ring
  | single v c => simp only [aux_sym_377, Finsupp.weight_single, nsmul_eq_mul]; ring

omit [Fact p.Prime] in
private theorem aux_mem_lem_2644 {S : Type} [CommRing S] [Algebra K S] (Φ : aux_sym_6310.aux_sym_6440 S)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) (u : aux_sym_384 dep → ℤ) (z : aux_sym_3628 p ι S)
    (hz : ∀ v : aux_sym_384 dep, (z v.1.1).coeff v.1.2 ∈ Φ.F (u v)) (a : aux_sym_87 dep) :
    ev K dep z (monomial a 1) ∈ Φ.F (Finsupp.weight u a) :=
  aux_sym_6310.aux_sym_6440.aeval_of_mvpoly_lem Φ hK u _ _ _ (fun v _ => hz v) fun b hb => by
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

variable [DecidableEq ι] {n : ℕ}

theorem finsupp_lem_56 (hn : ∀ l, dep l ≤ n) (T : Finset ι) (a : aux_sym_87 dep) :
    aux_sym_377 p (aux_sym_5845 T) a = Finsupp.weight (aux_sym_6278 p n T) a * ((p : ℝ) / (p : ℝ) ^ n) := by
  have hp : (p : ℝ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  rw [mul_div_assoc', finsupp_eq_of_finset_lem_6 hn T a, mul_div_cancel_right₀ _ hp]

private theorem mem_of_finset_lem_43 (hn : ∀ l, dep l ≤ n) (T : Finset ι) {x : ℕ} {P : AuxStruct4 K dep}
    (h : P ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K fun v => -(aux_sym_6278 p n T v : ℤ)).F (-(x : ℤ))) :
    P ∈ submoduleDef_52 p dep K (aux_sym_5845 T) (x * ((p : ℝ) / (p : ℝ) ^ n)) :=
  aux_iff_lem_1923.2 fun b hb => by
    have hb' := aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.1 h b hb
    rw [finsupp_eq_lem_23, neg_le_neg_iff] at hb'
    rw [finsupp_lem_56 hn]
    gcongr
    exact_mod_cast hb'

end degrees

section aux_sym_10631
variable (p : ℕ) [Fact p.Prime] {τ : Type} {dep : τ → ℕ} {n : ℕ}

private theorem aux_sym_9336 (l : τ) {j : ℕ} (hj : j < dep l) :
    (aux_sym_3790 p dep (aux_sym_1256.aux_sym_7932 p) l).coeff j = X (⟨(l, j), hj⟩ : aux_sym_384 dep) := by
  simp [aux_sym_3790, hj]
  rfl

private theorem coeff_eq_zero_lem_11 (l : τ) {j : ℕ} (hj : dep l ≤ j) :
    (aux_sym_3790 p dep (aux_sym_1256.aux_sym_7932 p) l).coeff j = 0 := by
  simp [aux_sym_3790, not_lt.2 hj]

variable [DecidableEq τ]

private theorem aux_mono_lem_84 (T : Finset τ) (y : aux_sym_3628 p τ (aux_sym_1256.aux_sym_7932 p)) :
    Monotone (ringHomFinsetComapDef dep (aux_sym_1256.aux_sym_7932 p) n T y).F :=
  fun _ _ h _ hP => AddSubgroup.mem_comap.2 (aux_sym_6310.aux_mono_lem_153 _ h (AddSubgroup.mem_comap.1 hP))

private theorem mem_of_finset_lem_47 (T : Finset τ) (y : aux_sym_3628 p τ (aux_sym_1256.aux_sym_7932 p))
    (P : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) dep) : P ∈ (ringHomFinsetComapDef dep (aux_sym_1256.aux_sym_7932 p) n T y).F 0 :=
  AddSubgroup.mem_comap.2 (mem_of_mvpoly_lem_45 _ _)

variable [Fintype τ]

private theorem finset_lem_73 (l : τ) (hl : dep l = n) (m : ℕ) :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p dep (aux_sym_1256.aux_sym_7932 p) n Finset.univ) 1 m (aux_sym_3790 p dep (aux_sym_1256.aux_sym_7932 p) l) := by
  simpa [hl] using mem_of_finset_lem_39 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (dep := dep) (n := n) .univ l m

private theorem finset_lem_78 (l : τ) (hl : dep l = n) (m : ℕ) :
    aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 (aux_sym_1256.aux_sym_7932 p) fun v : aux_sym_384 dep => -(aux_sym_6278 p n Finset.univ v : ℤ)) (-1) m
      (aux_sym_3790 p dep (aux_sym_1256.aux_sym_7932 p) l) := by
  intro j _
  by_cases hj : j < dep l
  · rw [aux_sym_9336 p l hj, show -1 * (p : ℤ) ^ j = -(aux_sym_6278 p n .univ ⟨(l, j), hj⟩ : ℤ) by
      simp [aux_sym_6278, hl]]
    exact aux_sym_6310.aux_mem_lem_2527 _ _
  · rw [coeff_eq_zero_lem_11 p l (not_lt.1 hj)]; exact zero_mem _

end aux_sym_10631

section split
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] {n s : ℕ}
  (p : ℕ) [Fact p.Prime]

variable (κ n) in
def auxDef_5295 : Bool × κ → ℕ := fun _ => n

variable (κ) in
def finsetDef_138 : Finset (Bool × κ) := Finset.univ.filter fun aux_sym_10091 => aux_sym_10091.1 = false

variable (κ) in
def finsetDef_370 : Finset (Bool × κ) := Finset.univ.filter fun aux_sym_10091 => aux_sym_10091.1 = true

variable (φ n s) in
def mvpolyAevalDef_58 (ρ : κ → MvPolynomial ι ℤ) :
    aux_sym_3628 p (Bool × κ) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_7386 ι κ φ n s)) := fun aux_sym_10091 =>
  if aux_sym_10091.1 then aeval (fun m => aux_sym_3790 p (aux_sym_7386 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) (.inl m)) (ρ aux_sym_10091.2) -
      aux_sym_3790 p (aux_sym_7386 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) (.inr (.inl aux_sym_10091.2))
  else aux_sym_3790 p (aux_sym_7386 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) (.inr (.inl aux_sym_10091.2))

private theorem coeff_mem_of_mvpoly_lem_9 (ρ : κ → MvPolynomial ι ℤ)
    (v : aux_sym_384 (auxDef_5295 κ n)) :
    (mvpolyAevalDef_58 φ n s p ρ v.1.1).coeff v.1.2 ∈
      (aux_sym_6310.mvpolyFinsetFinsuppDef_3 (aux_sym_1256.aux_sym_7932 p) fun w : aux_sym_384 (aux_sym_7386 ι κ φ n s) =>
        -(aux_sym_6278 p n (aux_sym_10646 (ι := ι) (φ := φ) (s := s) κ) w : ℤ)).F
        (-(aux_sym_6278 p n (finsetDef_138 κ) v : ℤ)) := by
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  cases b
  · have hj' : j < aux_sym_7386 ι κ φ n s (.inr (.inl c)) := hj
    have hw : (aux_sym_6278 p n (finsetDef_138 κ) ⟨((false, c), j), hj⟩ : ℤ) =
        aux_sym_6278 p n (aux_sym_10646 (ι := ι) (φ := φ) (s := s) κ) ⟨(.inr (.inl c), j), hj'⟩ := by
      have h1 : (false, c) ∈ finsetDef_138 κ := by simp [finsetDef_138]
      have h2 : (.inr (.inl c) : AuxNs6835 ι κ φ s) ∈ aux_sym_10646 κ := by simp [aux_sym_10646]
      simp only [aux_sym_6278, h1, h2, ↓reduceIte]
      rfl
    rw [hw, show (mvpolyAevalDef_58 φ n s p ρ (false, c)).coeff j = X ⟨(.inr (.inl c), j), hj'⟩ from
      aux_sym_9336 p _ hj']
    exact aux_sym_6310.aux_mem_lem_2527 _ _
  · rw [show (aux_sym_6278 p n (finsetDef_138 κ) ⟨((true, c), j), hj⟩ : ℤ) = 0 by simp [aux_sym_6278, finsetDef_138]]
    exact mem_of_mvpoly_lem_45 _ _

private theorem coeff_mem_of_mvpoly_lem_22 (hn : 0 < n) {k : ℕ} (z : ι → ℤ)
    (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (g : ι → Fin (auxDef_4559 ι n s k + 1)) (v : aux_sym_384 (auxDef_5295 κ n)) :
    (mvpolyAevalDef_58 φ n s p ρ v.1.1).coeff v.1.2 ∈
      (ringHomFinsetComapDef (aux_sym_7386 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) n (aux_sym_7844 κ i)
        (wittDef_21 p _ (aux_sym_2469 (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))).F
        (-(aux_sym_6278 p n (finsetDef_370 κ) v : ℤ)) := by
  let y := wittDef_21 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_2469 (s := s) (k := k) n z ρ u (.inr (.inr (i, g))))
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  cases b
  · rw [show (aux_sym_6278 p n (finsetDef_370 κ) ⟨((false, c), j), hj⟩ : ℤ) = 0 by simp [aux_sym_6278, finsetDef_370]]
    exact mem_of_finset_lem_47 p _ _ _
  let aux_sym_1371 := aux_sym_3628.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_7386 ι κ φ n s)) y
  have hU : ∀ l ∈ aux_sym_7844 κ i, aux_sym_7386 ι κ φ n s l = n →
      aux_sym_6310.aux_sym_3264 (ringHomFinsetComapDef (aux_sym_7386 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) n (aux_sym_7844 κ i) y) (-1) (n - 1)
        (aux_sym_3790 p (aux_sym_7386 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) l - aux_sym_1371 l) := fun l hl hd => by
    exact (ring_hom_mem_of_finset_lem (p := p) (K := aux_sym_1256.aux_sym_7932 p) (dep := aux_sym_7386 ι κ φ n s) (n := n)
      (aux_sym_7844 κ i) y l (m := n - 1) (by rw [hd]; omega)).aux_lem_439 (by simp [hl, hd])
  have h_step_52055 : ∀ l, aux_sym_1371 l = ((aux_sym_2469 (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l : ℤ) :
      WittVector p _) := fun l => map_intCast (WittVector.map _) _
  have h_step_43467 : aeval (fun m => aux_sym_1371 (.inl m)) (ρ c) = aux_sym_1371 (.inr (.inl c)) := by
    rw [show (fun m => aux_sym_1371 (.inl m)) = wittDef_21 p _ fun m =>
      aux_sym_2469 (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) (.inl m) from
      funext fun m => h_step_52055 (.inl m), AuxNs4345.witt_aeval_eq_of_mvpoly_lem_2, h_step_52055]
    rfl
  have hsub := AuxNs4345.aeval_of_witt_mvpoly_lem (aux_mono_lem_84 p (aux_sym_7844 κ i) y)
    (by norm_num : (-1 : ℤ) ≤ 0) (c := fun m => aux_sym_1371 (.inl m))
    (u := fun m => aux_sym_3790 p (aux_sym_7386 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) (.inl m))
    (fun m => by rw [h_step_52055]; exact AuxNs4345.witt_lem_18 _)
    (fun m => hU (.inl m) (by simp [aux_sym_7844]) rfl) (ρ c)
  have he : mvpolyAevalDef_58 φ n s p ρ (true, c) = (aeval (fun m => aux_sym_3790 p (aux_sym_7386 ι κ φ n s)
      (aux_sym_1256.aux_sym_7932 p) (.inl m)) (ρ c) - aeval (fun m => aux_sym_1371 (.inl m)) (ρ c)) +
      -(aux_sym_3790 p (aux_sym_7386 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) (.inr (.inl c)) - aux_sym_1371 (.inr (.inl c))) := by
    rw [h_step_43467]; simp only [mvpolyAevalDef_58, ↓reduceIte]; ring
  rw [show -(aux_sym_6278 p n (finsetDef_370 κ) ⟨((true, c), j), hj⟩ : ℤ) = -1 * (p : ℤ) ^ j by
    simp [aux_sym_6278, finsetDef_370, auxDef_5295], he]
  exact (hsub.add (hU _ (by simp [aux_sym_7844]) rfl).aux_sym_191) j (by have : j < n := hj; omega)

variable (κ n) in
def auxDef_12048 : aux_sym_3628 p κ (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_5295 κ n)) := fun c =>
  aux_sym_3790 p (auxDef_5295 κ n) (aux_sym_1256.aux_sym_7932 p) (false, c) +
    aux_sym_3790 p (auxDef_5295 κ n) (aux_sym_1256.aux_sym_7932 p) (true, c)

theorem finset_finsupp_lem_3 (B : aux_sym_87 (fun _ : κ => n)) (a : aux_sym_87 (auxDef_5295 κ n))
    (ha : a ∈ (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : κ => n) (auxDef_12048 κ n p) (monomial B 1)).support) :
    Finsupp.weight (aux_sym_6278 p n (.univ : Finset (Bool × κ))) a =
      Finsupp.weight (aux_sym_6278 p n (.univ : Finset κ)) B := by
  apply le_antisymm
  · have h := aux_mem_lem_2644 (auxDef_1737 p (auxDef_5295 κ n) (aux_sym_1256.aux_sym_7932 p) n .univ)
      (aux_sym_6310.aux_mem_lem_2219 _) (fun v => (aux_sym_6278 p n .univ v : ℤ)) (auxDef_12048 κ n p) (fun v => by
        rw [show (aux_sym_6278 p n .univ v : ℤ) = 1 * (p : ℤ) ^ v.1.2 by simp [aux_sym_6278]]
        exact ((finset_lem_73 p (dep := auxDef_5295 κ n) (false, v.1.1) rfl v.1.2).add
          (finset_lem_73 p (dep := auxDef_5295 κ n) (true, v.1.1) rfl v.1.2)) v.1.2 le_rfl) B
    have h2 := aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.1 h a ha
    rw [aux_sym_6310.finsupp_eq_lem_164, aux_sym_6310.finsupp_eq_lem_164] at h2
    exact_mod_cast h2
  · have h := aux_mem_lem_2644
      (aux_sym_6310.mvpolyFinsetFinsuppDef_3 (aux_sym_1256.aux_sym_7932 p) fun v : aux_sym_384 (auxDef_5295 κ n) => -(aux_sym_6278 p n .univ v : ℤ))
      (aux_sym_6310.aux_mem_lem_2219 _) (fun v => -(aux_sym_6278 p n .univ v : ℤ)) (auxDef_12048 κ n p) (fun v => by
        rw [show -(aux_sym_6278 p n .univ v : ℤ) = -1 * (p : ℤ) ^ v.1.2 by simp [aux_sym_6278]]
        exact ((finset_lem_78 p (dep := auxDef_5295 κ n) (false, v.1.1) rfl v.1.2).add
          (finset_lem_78 p (dep := auxDef_5295 κ n) (true, v.1.1) rfl v.1.2)) v.1.2 le_rfl) B
    have h2 := aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.1 h a ha
    rw [finsupp_eq_lem_23, finsupp_eq_lem_23, neg_le_neg_iff] at h2
    exact_mod_cast h2

omit [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] in
theorem aeval_of_mvpoly_lem_87 (ρ : κ → MvPolynomial ι ℤ) (B : aux_sym_87 (fun _ : κ => n)) :
    ev (aux_sym_1256.aux_sym_7932 p) (auxDef_5295 κ n) (mvpolyAevalDef_58 φ n s p ρ)
        (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : κ => n) (auxDef_12048 κ n p) (monomial B 1)) =
      algHomPrimeDef_14 (κ := κ) (φ := φ) (s := s) p n (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : κ => n)
        (fun c => aeval (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p)) (ρ c)) (monomial B 1)) := by
  simp only [ev]
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => aeval f (monomial B 1)) (funext fun v => ?_)
  obtain ⟨⟨c, j⟩, hj⟩ := v
  have hj' : j < n := hj
  let σ : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_5295 κ n) →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_7386 ι κ φ n s) :=
    (ev (aux_sym_1256.aux_sym_7932 p) (auxDef_5295 κ n) (mvpolyAevalDef_58 φ n s p ρ)).toRingHom
  let ε : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_7386 ι κ φ n s) :=
    (algHomPrimeDef_14 (κ := κ) (φ := φ) (s := s) p n).toRingHom
  have hε : ∀ m, WittVector.map ε (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) m) =
      aux_sym_3790 p (aux_sym_7386 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) (.inl m) := fun m => by
    refine WittVector.ext fun j => ?_
    by_cases hjm : j < n
    · rw [WittVector.map_coeff, aux_sym_9336 p (dep := fun _ : ι => n) m hjm,
        aux_sym_9336 p (dep := aux_sym_7386 ι κ φ n s) (.inl m) hjm]
      exact rename_X _ _
    · simp [aux_sym_3790, hjm, ε, algHomPrimeDef_14, aux_sym_7386]
  have aux_sym_6778 : WittVector.truncate n (WittVector.map σ (auxDef_12048 κ n p c)) =
      WittVector.truncate n
        (WittVector.map ε (aeval (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p)) (ρ c))) := by
    have hb : ∀ b : Bool, WittVector.truncate n
        (WittVector.map σ (aux_sym_3790 p (auxDef_5295 κ n) (aux_sym_1256.aux_sym_7932 p) (b, c))) =
        WittVector.truncate n (mvpolyAevalDef_58 φ n s p ρ (b, c)) := fun b =>
      witt_lem_63 (dep := auxDef_5295 κ n) (mvpolyAevalDef_58 φ n s p ρ) (b, c)
    rw [AuxNs4345.aeval_of_mvpoly_lem_11, funext hε, auxDef_12048, map_add, map_add, hb, hb, ← map_add]
    congr 1
    simp [mvpolyAevalDef_58]
  have h := congrArg (TruncatedWittVector.coeff ⟨j, hj'⟩) aux_sym_6778
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff,
    WittVector.map_coeff] at h

theorem mem_of_mvpoly_lem_7 (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k)
    (ρ : κ → MvPolynomial ι ℤ) (hρ : ∀ c, (ρ c).totalDegree ≤ k) (a : aux_sym_87 (auxDef_5295 κ n)) :
    ev (aux_sym_1256.aux_sym_7932 p) (auxDef_5295 κ n) (mvpolyAevalDef_58 φ n s p ρ) (monomial a 1) ∈
      submoduleDef_45 p (aux_sym_7386 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) (aux_sym_5845 .univ) (k * aux_sym_377 p (aux_sym_5845 .univ) a) := by
  have hm : Monotone (auxDef_1737 p (aux_sym_7386 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) n .univ).F :=
    aux_sym_6310.aux_mono_lem_153 _
  have hw : ∀ l : AuxNs6835 ι κ φ s, aux_sym_7386 ι κ φ n s l = n → ∀ m, aux_sym_6310.aux_sym_3264
      (auxDef_1737 p _ (aux_sym_1256.aux_sym_7932 p) n .univ) 1 m (aux_sym_3790 p _ (aux_sym_1256.aux_sym_7932 p) l) :=
    fun l hl m => finset_lem_73 p l hl m
  have hsplit : ∀ aux_sym_10091 m, aux_sym_6310.aux_sym_3264 (auxDef_1737 p _ (aux_sym_1256.aux_sym_7932 p) n .univ) k m
      (mvpolyAevalDef_58 φ n s p ρ aux_sym_10091) := fun ⟨b, c⟩ m => by
    have hy := (hw (.inr (.inl c)) rfl m).mono hm (by exact_mod_cast hk : (1 : ℤ) ≤ k)
    cases b
    · exact hy
    · have hr := AuxNs4345.aeval_of_witt_mvpoly_lem_2 hm zero_le_one (fun l => hw (.inl l) rfl m) (hρ c)
      change aux_sym_6310.aux_sym_3264 _ _ _ (_ - _)
      rw [sub_eq_add_neg]
      exact (hr.aux_lem_439 (by ring)).add hy.aux_sym_191
  have h := aux_mem_lem_2644 (auxDef_1737 p (aux_sym_7386 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) n .univ)
    (aux_sym_6310.aux_mem_lem_2219 _)
    (fun v => (k : ℤ) * (aux_sym_6278 p n .univ v : ℤ)) (mvpolyAevalDef_58 φ n s p ρ) (fun v => by
      rw [show (k : ℤ) * (aux_sym_6278 p n .univ v : ℤ) = k * (p : ℤ) ^ v.1.2 by simp [aux_sym_6278, auxDef_5295]]
      exact hsplit v.1.1 v.1.2 v.1.2 le_rfl) a
  rw [finsupp_eq_lem_65] at h
  refine aux_sym_6919.2 fun b hb => ?_
  have h2 := aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.1 h b hb
  rw [aux_sym_6310.finsupp_eq_lem_164] at h2
  rw [finsupp_lem_56 (aux_le_lem_10424 hn), finsupp_lem_56 (dep := auxDef_5295 κ n) (fun _ => le_rfl),
    ← mul_assoc]
  gcongr
  exact_mod_cast h2

theorem mem_of_mvpoly_lem_90 (hn : 0 < n) (ρ : κ → MvPolynomial ι ℤ)
    (a : aux_sym_87 (auxDef_5295 κ n)) :
    ev (aux_sym_1256.aux_sym_7932 p) (auxDef_5295 κ n) (mvpolyAevalDef_58 φ n s p ρ) (monomial a 1) ∈
      submoduleDef_52 p (aux_sym_7386 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) (aux_sym_5845 (aux_sym_10646 κ))
        (aux_sym_377 p (aux_sym_5845 (finsetDef_138 κ)) a) := by
  have h := aux_mem_lem_2644 (K := aux_sym_1256.aux_sym_7932 p) _
    (aux_sym_6310.aux_mem_lem_2219 _)
    _ (mvpolyAevalDef_58 φ n s p ρ) (coeff_mem_of_mvpoly_lem_9 p ρ) a
  rw [finsupp_eq_lem_23] at h
  rw [finsupp_lem_56 (dep := auxDef_5295 κ n) (fun _ => le_rfl)]
  exact mem_of_finset_lem_43 (aux_le_lem_10424 hn) _ h

theorem mem_of_mvpoly_lem_85 (hn : 0 < n) {k : ℕ} (z : ι → ℤ)
    (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (g : ι → Fin (auxDef_4559 ι n s k + 1)) (a : aux_sym_87 (auxDef_5295 κ n)) :
    aux_sym_79 (aux_sym_7386 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p)
             (wittDef_21 p _ (aux_sym_2469 (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
             (ev (aux_sym_1256.aux_sym_7932 p) (auxDef_5295 κ n) (mvpolyAevalDef_58 φ n s p ρ) (monomial a 1)) ∈
      submoduleDef_52 p (aux_sym_7386 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) (aux_sym_5845 (aux_sym_7844 κ i))
        (aux_sym_377 p (aux_sym_5845 (finsetDef_370 κ)) a) := by
  have h := aux_mem_lem_2644 (K := aux_sym_1256.aux_sym_7932 p) _ (fun _ => mem_of_finset_lem_47 p _ _ _) _
    (mvpolyAevalDef_58 φ n s p ρ)
    (coeff_mem_of_mvpoly_lem_22 p hn z ρ u i g) a
  rw [finsupp_eq_lem_23] at h
  rw [finsupp_lem_56 (dep := auxDef_5295 κ n) (fun _ => le_rfl)]
  exact mem_of_finset_lem_43 (aux_le_lem_10424 hn) _ (AddSubgroup.mem_comap.1 h)

end split

private theorem mem_of_list_lem_5 (p : ℕ) [Fact p.Prime] {τ V : Type} [DecidableEq τ]
    (dep : τ → ℕ) (N : ℝ) (y : V → τ → ℤ) (x₀ : aux_sym_7815 (aux_sym_5167.AuxNs4792 τ V)) (l : List (aux_sym_7815 (aux_sym_5167.AuxNs4792 τ
        V)))
    {q : aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N} (h₀ : q ∈ aux_sym_5167.aux_sym_10514.aux_sym_5434 p dep N y x₀)
    (h : ∀ x ∈ l, q ∈ aux_sym_5167.aux_sym_10514.aux_sym_5434 p dep N y x) :
    q ∈ aux_sym_5167.aux_sym_10514.aux_sym_5434 p dep N y (aux_sym_7815.listDef_3 x₀ l) := by
  induction l with
  | nil => exact h₀
  | cons x l ih =>
    change q ∈ aux_sym_5167.aux_sym_10514.aux_sym_5434 p dep N y x ⊓ aux_sym_5167.aux_sym_10514.aux_sym_5434 p dep N y (aux_sym_7815.listDef_3 x₀ l)
    exact Submodule.mem_inf.2 ⟨h x List.mem_cons_self, ih fun x' hx' => h x' (.tail _ hx')⟩

theorem coeff_sum_eq_of_mvpoly_lem_23 {τ K S : Type} [CommRing K] [CommRing S] [Algebra K S]
    (σ : MvPolynomial τ K →ₐ[K] S) (G : MvPolynomial τ K) (A : S) (P : (τ →₀ ℕ) → Prop)
    [DecidablePred P] :
    σ G * A = ∑ a ∈ G.support.filter (fun a => ¬ P a), G.coeff a • σ (monomial a 1) * A +
      ∑ a ∈ G.support.filter P, G.coeff a • σ (monomial a 1) * A := by
  rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  conv_lhs => rw [G.as_sum]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]

theorem aux_lem_32959 : mvpolyPrimeCardDef_14 := by
  intro hmono ι κ φ _ _ _ n s k _ _ _ hn hnk _ z ρ u p _ N y' hρ hcong i B A aux_sym_2868 hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (AuxNs6835 ι κ φ s)) l, 0 ≤ aux_sym_5845 T l := fun T l => by
    unfold aux_sym_5845; split_ifs <;> norm_num
  have aux_sym_3024 : ∀ v l, aux_sym_2469 (s := s) (k := k) n z ρ u v l ≡ y' v l
      [ZMOD (p : ℤ) ^ aux_sym_7386 ι κ φ n s l] := fun v l =>
    (hcong v l).symm.of_dvd (pow_dvd_pow _ (aux_le_lem_10424 hn l))
  rw [← aeval_of_mvpoly_lem_87 p ρ B,
    coeff_sum_eq_of_mvpoly_lem_23 _ _ A (fun a => auxDef_348 k s * N < aux_sym_377 p (aux_sym_5845 (finsetDef_138 κ)) a)]
  set G := ev (aux_sym_1256.aux_sym_7932 p) (fun _ : κ => n) (auxDef_12048 κ n p) (monomial B 1)
  set σ := ev (aux_sym_1256.aux_sym_7932 p) (auxDef_5295 κ n) (mvpolyAevalDef_58 φ n s p ρ)
  have aux_sym_8921 : ∀ a ∈ G.support, aux_sym_377 p (aux_sym_5845 .univ) a = aux_sym_377 p 1 B := fun a ha => by
    rw [show (1 : κ → ℝ) = aux_sym_5845 .univ from funext fun l => by simp [aux_sym_5845],
      finsupp_lem_56 (dep := auxDef_5295 κ n) (fun _ => le_rfl),
      finsupp_lem_56 (dep := fun _ : κ => n) (fun _ => le_rfl),
      finset_finsupp_lem_3 p B a ha]
  have h_step_50906 : ∀ S ⊆ G.support, ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈
      aux_sym_8139 p (aux_sym_7386 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) N := fun S hS =>
    Submodule.sum_mem _ fun a ha => by
      have h1 := mem_of_mvpoly_lem_7 (φ := φ) (s := s) p hn hk ρ hρ a
      rw [aux_sym_8921 a (hS ha), show (aux_sym_5845 .univ : AuxNs6835 ι κ φ s → ℝ) = 1 from
        funext fun l => by simp [aux_sym_5845]] at h1
      have h2 := aux_sym_3570 (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact aux_iff_lem_1151.2 fun b hb => (aux_sym_6919.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => auxDef_348 k s * N < aux_sym_377 p (aux_sym_5845 (finsetDef_138 κ)) a),
      G.coeff a • σ (monomial a 1) * A ∈
        submoduleComapDef (aux_sym_7386 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) (wittDef_21 p _ (y' (.inl ())))
          (aux_sym_5845 (aux_sym_10646 κ)) (auxDef_348 k s * N) := by
    refine hmono p _ (aux_sym_2469 (s := s) (k := k) n z ρ u (.inl ())) _ _ _ _
      (fun l _ => aux_sym_3024 _ l) subset_rfl ?_
    rw [show wittDef_21 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_2469 (s := s) (k := k) n z ρ u (.inl ())) = 0 from
      funext fun l => by simp [wittDef_21, aux_sym_2469], aux_eq_lem_5123]
    refine Submodule.sum_mem _ fun a ha => ?_
    have h1 : σ (monomial a 1) ∈ submoduleDef_80 p (aux_sym_7386 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p)
        (aux_sym_5845 (aux_sym_10646 κ)) (auxDef_348 k s * N) :=
      aux_iff_lem_549.2 fun b hb => (Finset.mem_filter.1 ha).2.trans_le
        (aux_iff_lem_1923.1 (mem_of_mvpoly_lem_90 (φ := φ) (s := s) p hn ρ a) b hb)
    have h2 := aux_mem_lem_1528 h1 (aux_iff_lem_1923.2 fun b _ => aux_le_lem_931 (hω _) b : A ∈ submoduleDef_52 p _ _ _ 0)
    rw [add_zero] at h2
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h2
  have h_step_27836 : ∀ g : ι → Fin (auxDef_4559 ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ auxDef_348 k s * N < aux_sym_377 p (aux_sym_5845 (finsetDef_138 κ)) a),
        G.coeff a • σ (monomial a 1) * A ∈
        submoduleComapDef (aux_sym_7386 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) (wittDef_21 p _ (y' (.inr (.inr (i, g)))))
          (aux_sym_5845 (aux_sym_7844 κ i)) (2 * auxDef_348 k s * N) := fun g => by
    refine hmono p _ (aux_sym_2469 (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))) _ _ _ _
      (fun l _ => aux_sym_3024 _ l) subset_rfl (Submodule.sum_mem _ fun a ha => ?_)
    obtain ⟨aux_sym_4153, aux_sym_2090⟩ := Finset.mem_filter.1 ha
    have hsplit : aux_sym_377 p (aux_sym_5845 .univ) a =
        aux_sym_377 p (aux_sym_5845 (finsetDef_138 κ)) a + aux_sym_377 p (aux_sym_5845 (finsetDef_370 κ)) a := by
      rw [← aux_eq_lem_6948]; congr 1; funext ⟨b, c⟩
      cases b <;> simp [aux_sym_5845, finsetDef_138, finsetDef_370]
    have hE : 2 * auxDef_348 k s * N < aux_sym_377 p (aux_sym_5845 (finsetDef_370 κ)) a := by
      have := aux_sym_8921 a aux_sym_4153; have := not_lt.1 aux_sym_2090; linarith
    have h1 : σ (monomial a 1) ∈ submoduleComapDef (aux_sym_7386 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p)
        (wittDef_21 p _ (aux_sym_2469 (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
        (aux_sym_5845 (aux_sym_7844 κ i)) (2 * auxDef_348 k s * N) :=
      Submodule.mem_comap.2 (aux_iff_lem_549.2 fun b hb =>
        hE.trans_le (aux_iff_lem_1923.1 (mem_of_mvpoly_lem_85 p hn z ρ u i g a) b hb))
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ (aux_mem_lem_796 (hω _) h1 A)
  refine ⟨add_mem (h_step_50906 _ (Finset.filter_subset _ _)) (h_step_50906 _ (Finset.filter_subset _ _)), ?_⟩
  change _ ∈ aux_sym_5167.aux_sym_10514.aux_sym_5434 p (aux_sym_7386 ι κ φ n s) N y' (finsetDef_76 κ n i) ⊔
    aux_sym_5167.aux_sym_10514.aux_sym_5434 p (aux_sym_7386 ι κ φ n s) N y' (auxDef_7834 κ n)
  refine Submodule.mem_sup.2
    ⟨⟨_, h_step_50906 _ (Finset.filter_subset _ _)⟩, ?_, ⟨_, h_step_50906 _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  refine mem_of_list_lem_5 p _ N y' _ _ (h_step_27836 _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact h_step_27836 g

end aux_sym_4781.aux_sym_319
