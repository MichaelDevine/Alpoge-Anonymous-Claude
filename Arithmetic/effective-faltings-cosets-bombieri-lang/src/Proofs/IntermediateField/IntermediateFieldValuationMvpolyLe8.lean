module
public import Proofs.Galois.GaloisIntermediateFieldNumberField29
public import Proofs.Valuation.ValuationMvpolyFinsetLe
public import Proofs.Valuation.ValuationMvpolyFinsetDefs

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs6531
open MvPolynomial

theorem aux_le_lem_10389 {E : Type} [Field E] (O : ValuationSubring E) (m : ℕ) :
    O.valuation (m : E) ≤ 1 :=
  (O.valuation_le_one_iff _).2 (natCast_mem O m)

theorem sum_le_lem_234 {E ι : Type} [Field E] [Fintype ι] (O : ValuationSubring E) {c h : ι → E}
    {γ : O.ValueGroup} (hc : ∀ i, c i ∈ O) (hh : ∀ i, O.valuation (h i) ≤ γ) :
    O.valuation (∑ i, c i * h i) ≤ γ :=
  O.valuation.map_sum_le fun i _ => by
    rw [map_mul]
    exact le_trans (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hc i))) (hh i)

theorem aux_le_lem_7965 {E : Type} [Field E] (O : ValuationSubring E) {c h : E} {γ : O.ValueGroup}
    (hc : c ∈ O) (hh : O.valuation h ≤ γ) : O.valuation (c * h) ≤ γ := by
  rw [map_mul]
  exact le_trans (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 hc)) hh

theorem aux_eq_lem_9859 {E : Type} [Field E] (O : ValuationSubring E) {p m : ℕ} (hp : p.Prime)
    (h_step_40064 : O.valuation (p : E) < 1) (hm : ¬ p ∣ m) : O.valuation (m : E) = 1 := by
  refine le_antisymm (aux_le_lem_10389 O m) (not_lt.1 fun hlt => ?_)
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_comm.1 (hp.coprime_iff_not_dvd.2 hm)))
  have hab' : (a : E) * (m : E) + (b : E) * (p : E) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → E) hab
  have hint : ∀ z : ℤ, O.valuation (z : E) ≤ 1 := fun z => (O.valuation_le_one_iff _).2 (intCast_mem O z)
  have : O.valuation (1 : E) < 1 := by
    rw [← hab']
    refine lt_of_le_of_lt (O.valuation.map_add _ _) (max_lt ?_ ?_) <;> rw [map_mul]
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' (hint a)) hlt
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' (hint b)) h_step_40064
  simp at this

theorem eval_eq_of_mvpoly_alg_hom_lem_4 {E σ F : Type} [Field E] [Fintype σ] [CommRing F] [Algebra F E] (τ : E ≃ₐ[F] E)
    (q : MvPolynomial σ E) (hq : ∀ m, τ (q.coeff m) = q.coeff m) (x : σ → E) :
    eval (fun i => τ (x i)) q = τ (eval x q) := by
  simp only [MvPolynomial.eval_eq, map_sum, map_mul, map_prod, map_pow, hq]

structure AuxNs361 (S : AuxNs1802) (O : ValuationSubring S.E) extends AuxStruct121 S O where
  n : ℕ
  f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E
  S₀ : AddSubgroup (S.G.AuxStruct13 S.E)
  G₀ : AddSubgroup (S.G.AuxStruct13 S.E)
  n_ne_zero : n ≠ 0
  eval_fld_3 : ∀ l, eval e (f l) = e l
  coeff_mem : ∀ l m, (f l).coeff m ∈ O
  le : S₀ ≤ G₀
  retract : ∀ p ∈ G₀, ∀ x, p.AuxNs346 x → x o = 1 → eval x (f o) ≠ 0 → ∃ p' : S.G.AuxStruct13 S.E,
    p'.AuxNs346 (fun l => eval x (f l)) ∧ p' - n • p ∈ S₀ ∧ ∀ s ∈ S₀, ∀ y, (p + s).AuxNs346 y → y o = 1 →
      eval y (f o) ≠ 0 → p'.AuxNs346 fun l => eval y (f l)

namespace AuxNs361
variable {S : AuxNs1802} {O : ValuationSubring S.E} (R : AuxNs361 S O)

def aux_sym_3151 (l : Fin (S.r + 1)) : Fin (S.r + 1) → S.E :=
  (eval_sum_le_of_mvpoly_lem O (R.f l) (R.coeff_mem l) R.e R.integral).choose

theorem aux_mem_lem_330 (l i : Fin (S.r + 1)) : R.aux_sym_3151 l i ∈ O :=
  (eval_sum_le_of_mvpoly_lem O (R.f l) (R.coeff_mem l) R.e R.integral).choose_spec.1 i

def aux_sym_378 (l i : Fin (S.r + 1)) : S.E := R.aux_sym_3151 l i - R.e l * R.aux_sym_3151 R.o i

theorem aux_mem_lem_1601 (l i : Fin (S.r + 1)) : R.aux_sym_378 l i ∈ O :=
  sub_mem (R.aux_mem_lem_330 l i) (mul_mem (R.integral l) (R.aux_mem_lem_330 R.o i))

def aux_sym_18 (X : S.G.AuxStruct13 S.E) : S.G.AuxStruct13 S.E :=
  open Classical in
  if h : ∃ Y : S.G.AuxStruct13 S.E, Y.AuxNs346 fun l => eval (R.aux_sym_313 X) (R.f l) then h.choose else 0

def aux_sym_10411 (X : S.G.AuxStruct13 S.E) : O.ValueGroup := R.size (R.aux_sym_18 X)

theorem approx {X : S.G.AuxStruct13 S.E} (hX : R.aux_sym_270 X) (l : Fin (S.r + 1)) :
    O.valuation (eval (R.aux_sym_313 X) (R.f l) - R.e l - ∑ i, R.aux_sym_3151 l i * (R.aux_sym_313 X i - R.e i)) ≤
      R.size X * R.size X := by
  have h := (eval_sum_le_of_mvpoly_lem O (R.f l) (R.coeff_mem l) R.e R.integral).choose_spec.2 (R.size X)
    (R.aux_sym_313 X - R.e) hX.aux_lt_lem_939.le ((R.aux_iff_lem_185 _ _).1 le_rfl)
  simpa [aux_sym_3151, R.eval_fld_3] using h

theorem eval_le_lem_19 {X : S.G.AuxStruct13 S.E} (hX : R.aux_sym_270 X) (l : Fin (S.r + 1)) :
    O.valuation (eval (R.aux_sym_313 X) (R.f l) - R.e l) ≤ R.size X := by
  have h1 := le_trans (R.approx hX l) (mul_le_of_le_one_left' hX.aux_lt_lem_939.le)
  have h2 := sum_le_lem_234 O (R.aux_mem_lem_330 l) ((R.aux_iff_lem_185 X _).1 le_rfl)
  simpa using O.valuation.map_add_le h1 h2

theorem eval_le_lem_27 {X : S.G.AuxStruct13 S.E} (hX : R.aux_sym_270 X) :
    O.valuation (eval (R.aux_sym_313 X) (R.f R.o) - 1) ≤ R.size X := by
  simpa [R.aux_sym_9201.2.1] using R.eval_le_lem_19 hX R.o

theorem eval_eq_lem_103 {X : S.G.AuxStruct13 S.E} (hX : R.aux_sym_270 X) :
    O.valuation (eval (R.aux_sym_313 X) (R.f R.o)) = 1 := by
  have h := lt_of_le_of_lt (R.eval_le_lem_27 hX) hX.aux_lt_lem_939
  rw [← map_one O.valuation] at h ⊢
  exact Valuation.map_eq_of_sub_lt _ h

theorem eval_ne_zero_lem_28 {X : S.G.AuxStruct13 S.E} (hX : R.aux_sym_270 X) : eval (R.aux_sym_313 X) (R.f R.o) ≠ 0 := by
  intro h
  have := R.eval_eq_lem_103 hX
  rw [h, map_zero] at this
  exact zero_ne_one this

theorem eq_of_eval_lem_4 {X Y : S.G.AuxStruct13 S.E} (hY : Y.AuxNs346 fun l => eval (R.aux_sym_313 X) (R.f l)) : R.aux_sym_18 X = Y := by
  have h : ∃ Y : S.G.AuxStruct13 S.E, Y.AuxNs346 fun l => eval (R.aux_sym_313 X) (R.f l) := ⟨Y, hY⟩
  rw [aux_sym_18, dif_pos h]
  exact AuxNs3590.AuxStruct13.AuxNs346.ext h.choose_spec hY

theorem eval_mem_lem_4 {X : S.G.AuxStruct13 S.E} (hX : R.aux_sym_270 X) (hG : X ∈ R.G₀) :
    (R.aux_sym_18 X).AuxNs346 (fun l => eval (R.aux_sym_313 X) (R.f l)) ∧ R.aux_sym_18 X - R.n • X ∈ R.S₀ := by
  obtain ⟨p', hp', hsub, -⟩ := R.retract X hG _ hX.aux_sym_10975.1 hX.aux_sym_10975.2 (R.eval_ne_zero_lem_28 hX)
  rw [R.eq_of_eval_lem_4 hp']
  exact ⟨hp', hsub⟩

theorem aux_lem_24690 {X X' : S.G.AuxStruct13 S.E} (hX : R.aux_sym_270 X) (hG : X ∈ R.G₀) (hX' : R.aux_sym_270 X')
    (hs : X' - X ∈ R.S₀) : R.aux_sym_18 X' = R.aux_sym_18 X := by
  obtain ⟨p', hp', -, hinv⟩ := R.retract X hG _ hX.aux_sym_10975.1 hX.aux_sym_10975.2 (R.eval_ne_zero_lem_28 hX)
  have h := hinv (X' - X) hs (R.aux_sym_313 X') (by simpa using hX'.aux_sym_10975.1) hX'.aux_sym_10975.2 (R.eval_ne_zero_lem_28 hX')
  rw [R.eq_of_eval_lem_4 hp', R.eq_of_eval_lem_4 h]

theorem eval_eq_lem_10 {X : S.G.AuxStruct13 S.E} (hX : R.aux_sym_270 X) (hG : X ∈ R.G₀) :
    (R.aux_sym_18 X).AuxNs346 (R.aux_sym_313 (R.aux_sym_18 X)) ∧ R.aux_sym_313 (R.aux_sym_18 X) R.o = 1 ∧
      R.aux_sym_313 (R.aux_sym_18 X) = fun l => (eval (R.aux_sym_313 X) (R.f R.o))⁻¹ * eval (R.aux_sym_313 X) (R.f l) := by
  have aux_sym_8036 := R.eval_ne_zero_lem_28 hX
  have hh := (R.eval_mem_lem_4 hX hG).1.smul (inv_ne_zero aux_sym_8036)
  have ho : ((eval (R.aux_sym_313 X) (R.f R.o))⁻¹ • fun l => eval (R.aux_sym_313 X) (R.f l)) R.o = 1 := by
    simp [aux_sym_8036]
  have hc := R.aux_eq_lem_1202 hh ho
  refine ⟨hc ▸ hh, hc ▸ ho, ?_⟩
  rw [hc]
  rfl

theorem sum_le_lem_46 {X : S.G.AuxStruct13 S.E} (hX : R.aux_sym_270 X) (hG : X ∈ R.G₀) (l : Fin (S.r + 1)) :
    O.valuation (R.aux_sym_313 (R.aux_sym_18 X) l - R.e l - ∑ i, R.aux_sym_378 l i * (R.aux_sym_313 X i - R.e i)) ≤
      R.size X * R.size X := by
  have aux_sym_8036 := R.eval_ne_zero_lem_28 hX
  have hvo := R.eval_eq_lem_103 hX
  set γ := R.size X
  set aux_sym_6762 := eval (R.aux_sym_313 X) (R.f R.o)
  set aux_sym_6424 := eval (R.aux_sym_313 X) (R.f l)
  set al := ∑ i, R.aux_sym_3151 l i * (R.aux_sym_313 X i - R.e i)
  set aux_sym_5380 := ∑ i, R.aux_sym_3151 R.o i * (R.aux_sym_313 X i - R.e i)
  have hγ : γ ≤ 1 := hX.aux_lt_lem_939.le
  have h_step_4689 : γ * γ ≤ γ := mul_le_of_le_one_left' hγ
  have h_step_32379 : O.valuation (aux_sym_6424 - R.e l - al) ≤ γ * γ := R.approx hX l
  have hro : O.valuation (aux_sym_6762 - 1 - aux_sym_5380) ≤ γ * γ := by simpa [R.aux_sym_9201.2.1] using R.approx hX R.o
  have aux_sym_8854 : O.valuation al ≤ γ := sum_le_lem_234 O (R.aux_mem_lem_330 l) ((R.aux_iff_lem_185 X _).1 le_rfl)
  have hao : O.valuation aux_sym_5380 ≤ γ := sum_le_lem_234 O (R.aux_mem_lem_330 R.o) ((R.aux_iff_lem_185 X _).1 le_rfl)
  have h_step_5609 : O.valuation (aux_sym_6762 - 1) ≤ γ := R.eval_le_lem_27 hX
  have hsum : ∑ i, R.aux_sym_378 l i * (R.aux_sym_313 X i - R.e i) = al - R.e l * aux_sym_5380 := by
    show ∑ i, (R.aux_sym_3151 l i - R.e l * R.aux_sym_3151 R.o i) * (R.aux_sym_313 X i - R.e i) =
      ∑ i, R.aux_sym_3151 l i * (R.aux_sym_313 X i - R.e i) - R.e l * ∑ i, R.aux_sym_3151 R.o i * (R.aux_sym_313 X i - R.e i)
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have key : R.aux_sym_313 (R.aux_sym_18 X) l - R.e l - ∑ i, R.aux_sym_378 l i * (R.aux_sym_313 X i - R.e i) =
      aux_sym_6762⁻¹ * ((aux_sym_6424 - R.e l - al) - R.e l * (aux_sym_6762 - 1 - aux_sym_5380) - (al - R.e l * aux_sym_5380) * (aux_sym_6762 - 1)) := by
    rw [hsum, (R.eval_eq_lem_10 hX hG).2.2]
    have hinv : aux_sym_6762⁻¹ * aux_sym_6762 = 1 := inv_mul_cancel₀ aux_sym_8036
    dsimp only
    linear_combination (R.e l + al - R.e l * aux_sym_5380) * hinv
  rw [key, map_mul, map_inv₀, hvo, inv_one, one_mul]
  refine O.valuation.map_sub_le (O.valuation.map_sub_le h_step_32379 (aux_le_lem_7965 O (R.integral l) hro)) ?_
  rw [map_mul]
  exact mul_le_mul' (O.valuation.map_sub_le aux_sym_8854 (aux_le_lem_7965 O (R.integral l) hao)) h_step_5609

theorem aux_le_lem_4323 {X : S.G.AuxStruct13 S.E} (hX : R.aux_sym_270 X) (hG : X ∈ R.G₀) :
    R.aux_sym_270 (R.aux_sym_18 X) ∧ R.size (R.aux_sym_18 X) ≤ R.size X := by
  have hle : ∀ l, O.valuation (R.aux_sym_313 (R.aux_sym_18 X) l - R.e l) ≤ R.size X := fun l => by
    have h1 := le_trans (R.sum_le_lem_46 hX hG l) (mul_le_of_le_one_left' hX.aux_lt_lem_939.le)
    have h2 := sum_le_lem_234 O (R.aux_mem_lem_1601 l) ((R.aux_iff_lem_185 X _).1 le_rfl)
    simpa using O.valuation.map_add_le h1 h2
  have hc := R.eval_eq_lem_10 hX hG
  exact ⟨⟨_, hc.1, hc.2.1, fun l => lt_of_le_of_lt (hle l) hX.aux_lt_lem_939⟩, (R.aux_iff_lem_185 _ _).2 hle⟩

theorem aux_mem_lem_1504 {X : S.G.AuxStruct13 S.E} (hX : R.aux_sym_270 X) (hG : X ∈ R.G₀) : R.aux_sym_18 X ∈ R.G₀ := by
  have h := R.le (R.eval_mem_lem_4 hX hG).2
  simpa using R.G₀.add_mem h (R.G₀.nsmul_mem hG R.n)

theorem aux_eq_zero_lem_358 : R.aux_sym_18 0 = 0 := by
  apply R.eq_of_eval_lem_4
  rw [AuxStruct121.aux_eq_lem_9670]
  simpa [R.eval_fld_3] using R.fld_1846

theorem aux_eq_zero_lem_925 : R.aux_sym_10411 0 = 0 := by
  rw [aux_sym_10411, aux_eq_zero_lem_358, AuxStruct121.aux_eq_zero_lem_4]

theorem aux_le_lem_2767 {X : S.G.AuxStruct13 S.E} (hX : R.aux_sym_270 X) (hG : X ∈ R.G₀) : R.aux_sym_10411 X ≤ R.size X :=
  (R.aux_le_lem_4323 hX hG).2

theorem eq_of_alg_hom_lem_67 (τ : S.E ≃ₐ[S.k] S.E) {Y : S.G.AuxStruct13 S.E} {y} (hY : Y.AuxNs346 y) (hy : y R.o = 1) :
    R.aux_sym_313 (S.aux_sym_47 τ Y) = fun l => τ (y l) :=
  R.aux_eq_lem_1202 (S.G.aux_lem_17408 S.homogeneous (τ : S.E →ₐ[S.k] S.E) hY) (by simp [hy])

theorem eq_of_alg_hom_coeff_lem (τ : S.E ≃ₐ[S.k] S.E) (hτ : ∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) {X : S.G.AuxStruct13 S.E}
    (hX : R.aux_sym_270 X) (hG : X ∈ R.G₀) (hs : S.aux_sym_47 τ X - X ∈ R.S₀) : S.aux_sym_47 τ (R.aux_sym_18 X) = R.aux_sym_18 X := by
  obtain ⟨p', hp', -, hinv⟩ := R.retract X hG _ hX.aux_sym_10975.1 hX.aux_sym_10975.2 (R.eval_ne_zero_lem_28 hX)
  have h_step_31128 : (S.aux_sym_47 τ X).AuxNs346 fun l => τ (R.aux_sym_313 X l) :=
    S.G.aux_lem_17408 S.homogeneous (τ : S.E →ₐ[S.k] S.E) hX.aux_sym_10975.1
  have h_step_49954 : (X + (S.aux_sym_47 τ X - X)).AuxNs346 fun l => τ (R.aux_sym_313 X l) := by
    simpa using h_step_31128
  have ho : (fun l => τ (R.aux_sym_313 X l)) R.o = 1 := by simp [hX.aux_sym_10975.2]
  have hfo : eval (fun l => τ (R.aux_sym_313 X l)) (R.f R.o) ≠ 0 := by
    rw [eval_eq_of_mvpoly_alg_hom_lem_4 τ _ (hτ R.o)]
    exact (map_ne_zero τ).2 (R.eval_ne_zero_lem_28 hX)
  have h := hinv _ hs _ h_step_49954 ho hfo
  simp only [eval_eq_of_mvpoly_alg_hom_lem_4 τ _ (hτ _)] at h
  rw [R.eq_of_eval_lem_4 hp']
  exact AuxNs3590.AuxStruct13.AuxNs346.ext (S.G.aux_lem_17408 S.homogeneous (τ : S.E →ₐ[S.k] S.E) hp') h

theorem aux_lem_31132 (I : Set (S.E ≃ₐ[S.k] S.E))
    (hI : ∀ τ ∈ I, (∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) ∧ ∀ l, τ (R.e l) = R.e l)
    {X : S.G.AuxStruct13 S.E} (hX : R.aux_sym_270 X) (hG : X ∈ R.G₀) (hs : ∀ τ ∈ I, S.aux_sym_47 τ X - X ∈ R.S₀) :
    ∃ a, (∀ τ ∈ I, τ a = a) ∧ O.valuation a = R.aux_sym_10411 X := by
  obtain ⟨l, hl⟩ := R.aux_eq_lem_5524 (R.aux_sym_18 X)
  have hc := R.eval_eq_lem_10 hX hG
  refine ⟨R.aux_sym_313 (R.aux_sym_18 X) l - R.e l, fun τ hτ => ?_, hl.symm⟩
  have h := R.eq_of_alg_hom_lem_67 τ hc.1 hc.2.1
  rw [R.eq_of_alg_hom_coeff_lem τ (hI τ hτ).1 hX hG (hs τ hτ)] at h
  rw [map_sub, (hI τ hτ).2 l, ← congrFun h l]

theorem aux_lem_13086 {X : S.G.AuxStruct13 S.E} (hX : R.aux_sym_270 X) (hG : X ∈ R.G₀) :
    R.aux_sym_18 (R.n • X) = R.aux_sym_18 (R.aux_sym_18 X) := by
  refine R.aux_lem_24690 (R.aux_le_lem_4323 hX hG).1 (R.aux_mem_lem_1504 hX hG) (AuxStruct121.aux_sym_270.aux_lem_143 _ hX R.n).1 ?_
  rw [← neg_sub]
  exact R.S₀.neg_mem (R.eval_mem_lem_4 hX hG).2

theorem aux_le_lem_10478 {X : S.G.AuxStruct13 S.E} (hX : R.aux_sym_270 X) (hG : X ∈ R.G₀) : R.aux_sym_10411 (R.n • X) ≤ R.aux_sym_10411 X := by
  rw [aux_sym_10411, aux_sym_10411, R.aux_lem_13086 hX hG]
  exact (R.aux_le_lem_4323 (R.aux_le_lem_4323 hX hG).1 (R.aux_mem_lem_1504 hX hG)).2

theorem aux_eq_lem_14561 {X : S.G.AuxStruct13 S.E} (hX : R.aux_sym_270 X) (hG : X ∈ R.G₀) {j : ℕ} (hj : j ≠ 0)
    (hper : (R.n ^ j) • X = X) : R.aux_sym_10411 (R.n • X) = R.aux_sym_10411 X := by
  have hk : ∀ k (Y : S.G.AuxStruct13 S.E), R.aux_sym_270 Y → Y ∈ R.G₀ → R.aux_sym_10411 ((R.n ^ k) • Y) ≤ R.aux_sym_10411 Y := by
    intro k
    induction k with
    | zero => intro Y _ _; simp
    | succ k ih =>
      intro Y hY h_step_52789
      rw [pow_succ, ← smul_smul]
      exact le_trans (ih _ (AuxStruct121.aux_sym_270.aux_lem_143 _ hY R.n).1 (R.G₀.nsmul_mem h_step_52789 _)) (R.aux_le_lem_10478 hY h_step_52789)
  refine le_antisymm (R.aux_le_lem_10478 hX hG) ?_
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  have h := hk i _ (AuxStruct121.aux_sym_270.aux_lem_143 _ hX R.n).1 (R.G₀.nsmul_mem hG _)
  rwa [smul_smul, ← pow_succ, hper] at h

theorem aux_eq_lem_8473 {X : S.G.AuxStruct13 S.E} (hX : R.aux_sym_270 X) (hG : X ∈ R.G₀) (p : ℕ) :
    R.aux_sym_18 (R.n • p • X) = R.aux_sym_18 (p • R.aux_sym_18 X) := by
  refine R.aux_lem_24690 (AuxStruct121.aux_sym_270.aux_lem_143 _ (R.aux_le_lem_4323 hX hG).1 p).1 (R.G₀.nsmul_mem (R.aux_mem_lem_1504 hX hG) _)
    (AuxStruct121.aux_sym_270.aux_lem_143 _ (AuxStruct121.aux_sym_270.aux_lem_143 _ hX p).1 R.n).1 ?_
  rw [smul_comm, ← nsmul_sub, ← neg_sub]
  exact R.S₀.nsmul_mem (R.S₀.neg_mem (R.eval_mem_lem_4 hX hG).2) _

theorem aux_le_lem_6948 {X : S.G.AuxStruct13 S.E} (hX : R.aux_sym_270 X) (hG : X ∈ R.G₀) (p : ℕ) :
    R.aux_sym_10411 (R.n • p • X) ≤ max (O.valuation (p : S.E)) (R.aux_sym_10411 X) * R.aux_sym_10411 X := by
  have hQ := (R.aux_le_lem_4323 hX hG).1
  rw [aux_sym_10411, R.aux_eq_lem_8473 hX hG p]
  exact le_trans (R.aux_le_lem_4323 (AuxStruct121.aux_sym_270.aux_lem_143 _ hQ p).1 (R.G₀.nsmul_mem (R.aux_mem_lem_1504 hX hG) _)).2 (AuxStruct121.aux_sym_270.aux_le_lem_7548 _ hQ p)

theorem aux_le_lem_4675 {X : S.G.AuxStruct13 S.E} (hX : R.aux_sym_270 X) (hG : X ∈ R.G₀) (p : ℕ)
    (hn : R.aux_sym_10411 (R.n • X) = R.aux_sym_10411 X) (hp : R.aux_sym_10411 X < O.valuation (p : S.E)) :
    O.valuation (p : S.E) * R.aux_sym_10411 X ≤ R.aux_sym_10411 (R.n • p • X) := by
  set γ := R.aux_sym_10411 X with h_step_12806
  rcases eq_or_ne γ 0 with h0 | h0
  · rw [h0, mul_zero]; exact zero_le'
  set Q := R.aux_sym_18 X
  have hQ := (R.aux_le_lem_4323 hX hG).1
  have h_step_10104 := R.aux_mem_lem_1504 hX hG
  have hpQ := (AuxStruct121.aux_sym_270.aux_lem_143 _ hQ p).1
  have h_step_4216 := R.G₀.nsmul_mem h_step_10104 p
  have h_step_33313 : γ ≤ 1 := hQ.aux_lt_lem_939.le
  have aux_sym_2965 : R.size (p • Q) ≤ γ := le_trans (AuxStruct121.aux_sym_270.aux_le_lem_7548 _ hQ p)
    (mul_le_of_le_one_left' (max_le (aux_le_lem_10389 O p) h_step_33313))
  have h_step_31180 : R.size (R.aux_sym_18 Q) = γ := by rw [← hn, aux_sym_10411, R.aux_lem_13086 hX hG]
  obtain ⟨l, hl⟩ := R.aux_eq_lem_5524 (R.aux_sym_18 Q)
  have h1 := (AuxStruct121.aux_sym_270.aux_lem_143 _ hQ p).2
  have h2 := le_trans (R.sum_le_lem_46 hpQ h_step_4216 l) (mul_le_mul' aux_sym_2965 aux_sym_2965)
  have h3 := R.sum_le_lem_46 hQ h_step_10104 l
  have hmid : O.valuation (∑ i, R.aux_sym_378 l i * (R.aux_sym_313 (p • Q) i - R.e i - p * (R.aux_sym_313 Q i - R.e i))) ≤ γ * γ :=
    sum_le_lem_234 O (R.aux_mem_lem_1601 l) h1
  have aux_sym_8526 : R.aux_sym_313 (R.aux_sym_18 (p • Q)) l - R.e l - p * (R.aux_sym_313 (R.aux_sym_18 Q) l - R.e l) =
      (R.aux_sym_313 (R.aux_sym_18 (p • Q)) l - R.e l - ∑ i, R.aux_sym_378 l i * (R.aux_sym_313 (p • Q) i - R.e i)) +
      ∑ i, R.aux_sym_378 l i * (R.aux_sym_313 (p • Q) i - R.e i - p * (R.aux_sym_313 Q i - R.e i)) -
      p * (R.aux_sym_313 (R.aux_sym_18 Q) l - R.e l - ∑ i, R.aux_sym_378 l i * (R.aux_sym_313 Q i - R.e i)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    ring
  have h_step_41736 : O.valuation (R.aux_sym_313 (R.aux_sym_18 (p • Q)) l - R.e l - p * (R.aux_sym_313 (R.aux_sym_18 Q) l - R.e l)) ≤ γ * γ := by
    rw [aux_sym_8526]
    exact O.valuation.map_sub_le (O.valuation.map_add_le h2 hmid)
      (aux_le_lem_7965 O (natCast_mem O p) h3)
  have h_step_34892 : O.valuation ((p : S.E) * (R.aux_sym_313 (R.aux_sym_18 Q) l - R.e l)) = O.valuation (p : S.E) * γ := by
    rw [map_mul, ← hl, h_step_31180]
  have hlt : γ * γ < O.valuation (p : S.E) * γ := mul_lt_mul_of_pos_right hp (zero_lt_iff.2 h0)
  have heq := Valuation.map_eq_of_sub_lt _ (lt_of_le_of_lt h_step_41736 (h_step_34892 ▸ hlt))
  rw [aux_sym_10411, R.aux_eq_lem_8473 hX hG p, ← h_step_34892, ← heq]
  exact Finset.le_sup' (fun l => O.valuation (R.aux_sym_313 (R.aux_sym_18 (p • Q)) l - R.e l)) (Finset.mem_univ l)

end AuxNs361

theorem aux_eq_zero_lem_19 {Γ : Type} [LinearOrder Γ] [Zero Γ] (V : ℕ → Γ) (A : Set Γ) (hA : A.Finite)
    (hmem : ∀ i, V i ≠ 0 → V i ∈ A) (h_step_31253 : ∀ i, V i ≠ 0 → V (i + 1) < V i)
    (hz : ∀ i, V i = 0 → V (i + 1) = 0) : V hA.toFinset.card = 0 := by
  classical
  by_contra hK
  set K := hA.toFinset.card
  have aux_sym_8036 : ∀ i ≤ K, V i ≠ 0 := by
    intro i hi h0
    apply hK
    have h : ∀ k, V (i + k) = 0 := fun k => by
      induction k with
      | zero => exact h0
      | succ k ih => exact hz _ ih
    simpa [Nat.add_sub_cancel' hi] using h (K - i)
  have hanti : ∀ i j, i < j → j ≤ K → V j < V i := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | h
      · exact lt_trans (h_step_31253 j (aux_sym_8036 j (by omega))) (ih h (by omega))
      · subst h; exact h_step_31253 i (aux_sym_8036 i (by omega))
  have hinj : Set.InjOn V (Finset.range (K + 1) : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    by_contra hij'
    rcases lt_or_gt_of_ne hij' with h | h
    · exact (hanti i j h (by omega)).ne hij.symm
    · exact (hanti j i h (by omega)).ne hij
  have hcard := Finset.card_le_card_of_injOn V (s := Finset.range (K + 1)) (t := hA.toFinset)
    (by intro i hi; exact hA.mem_toFinset.2 (hmem i (aux_sym_8036 i (by simp at hi; omega)))) hinj
  simp only [Finset.card_range] at hcard
  omega

theorem AuxNs361.aux_sym_385 {S : AuxNs1802} {O : ValuationSubring S.E} (R : AuxNs361 S O)
    (hunit : O.valuation (R.n : S.E) = 1) (p : ℕ) (hp : p.Prime) (h_step_40064 : O.valuation (p : S.E) < 1)
    (I : Set (S.E ≃ₐ[S.k] S.E))
    (hI : ∀ τ ∈ I, (∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) ∧ ∀ l, τ (R.e l) = R.e l)
    (h_step_44751 : algHomDef_112 O p I) : ∃ K : ℕ, ∀ (w : S.G.AuxStruct13 S.E) (a : ℕ), w ∈ R.G₀ → R.aux_sym_270 w → p ^ a • w = 0 →
      (∀ τ ∈ I, S.aux_sym_47 τ w - w ∈ R.S₀) → (R.n * p ^ K) • w ∈ R.S₀ := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  refine ⟨h_step_44751.toFinset.card, ?_⟩
  intro w a hG hw hpa hτ
  have hpn : ¬ p ∣ R.n := by
    rintro ⟨t, ht⟩
    have h : O.valuation (R.n : S.E) < 1 := by
      rw [ht, Nat.cast_mul, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (aux_le_lem_10389 O t)) h_step_40064
    rw [hunit] at h
    exact lt_irrefl _ h
  set X : ℕ → S.G.AuxStruct13 S.E := fun i => p ^ i • w with h_step_47152
  have h_step_9071 : ∀ i, X i ∈ R.G₀ := fun i => R.G₀.nsmul_mem hG _
  have hXs : ∀ i, R.aux_sym_270 (X i) := fun i => (AuxStruct121.aux_sym_270.aux_lem_143 _ hw _).1
  have h_step_30327 : ∀ i, X (i + 1) = p • X i := fun i => by
    simp only [h_step_47152, pow_succ, smul_smul, mul_comm]
  have h_step_2296 : ∀ i, ∀ τ ∈ I, S.aux_sym_47 τ (X i) - X i ∈ R.S₀ := fun i τ h_step_29174 => by
    simp only [h_step_47152, map_nsmul, ← nsmul_sub]
    exact R.S₀.nsmul_mem (hτ τ h_step_29174) _
  obtain ⟨t, ht⟩ : p ^ a ∣ R.n ^ (p ^ a).totient - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ R.n_ne_zero))).1
      (Nat.ModEq.pow_totient (Nat.Coprime.pow_right a
        (Nat.coprime_comm.1 (hp.coprime_iff_not_dvd.2 hpn)))).symm
  have hj : (p ^ a).totient ≠ 0 := (Nat.totient_pos.2 (pow_pos hp.pos a)).ne'
  have hper : ∀ i, (R.n ^ (p ^ a).totient) • X i = X i := fun i => by
    have h1 : R.n ^ (p ^ a).totient = p ^ a * t + 1 := by
      have := Nat.one_le_iff_ne_zero.2 (pow_ne_zero (p ^ a).totient R.n_ne_zero)
      omega
    rw [h1, add_nsmul, one_nsmul, mul_comm, ← smul_smul, h_step_47152]
    simp only [smul_comm (p ^ a) (p ^ i) w, hpa, smul_zero, zero_add]
  set V : ℕ → O.ValueGroup := fun i => R.aux_sym_10411 (X i) with h_step_49860
  have hn : ∀ i, R.aux_sym_10411 (R.n • X i) = R.aux_sym_10411 (X i) := fun i => R.aux_eq_lem_14561 (hXs i) (h_step_9071 i) hj (hper i)
  have aux_sym_5024 : ∀ i, V (i + 1) ≤ max (O.valuation (p : S.E)) (V i) * V i := fun i => by
    have h := R.aux_le_lem_6948 (hXs i) (h_step_9071 i) p
    rw [← h_step_30327, hn (i + 1)] at h
    exact h
  have h_step_13577 : ∀ i, V i < 1 := fun i => lt_of_le_of_lt (R.aux_le_lem_2767 (hXs i) (h_step_9071 i)) (hXs i).aux_lt_lem_939
  have h_step_31253 : ∀ i, V i ≠ 0 → V (i + 1) < V i := fun i h0 =>
    lt_of_le_of_lt (aux_sym_5024 i) (by
      simpa using mul_lt_mul_of_pos_right (max_lt h_step_40064 (h_step_13577 i)) (zero_lt_iff.2 h0))
  have hz : ∀ i, V i = 0 → V (i + 1) = 0 := fun i h0 =>
    le_antisymm (by simpa [h0] using aux_sym_5024 i) zero_le'
  have aux_sym_9899 : ∀ i, a ≤ i → V i = 0 := fun i hi => by
    have h_step_54353 : X i = 0 := by
      simp only [h_step_47152]
      rw [show p ^ i = p ^ (i - a) * p ^ a by rw [← pow_add, Nat.sub_add_cancel hi], ← smul_smul, hpa,
        smul_zero]
    simp only [h_step_49860, h_step_54353, R.aux_eq_zero_lem_925]
  have h_step_8715 : O.valuation (p : S.E) ≠ 0 := by
    rw [Ne, map_eq_zero]
    exact_mod_cast hp.ne_zero
  have aux_sym_8976 : ∀ i, V i ≠ 0 → O.valuation (p : S.E) ≤ V i := by
    intro i h0
    by_contra hcon
    push_neg at hcon
    have key : ∀ k, V (i + k) ≠ 0 ∧ V (i + k) < O.valuation (p : S.E) := by
      intro k
      induction k with
      | zero => exact ⟨h0, hcon⟩
      | succ k ih =>
        have hl := R.aux_le_lem_4675 (hXs (i + k)) (h_step_9071 (i + k)) p (hn (i + k)) ih.2
        rw [← h_step_30327, hn (i + k + 1)] at hl
        refine ⟨fun h_step_18726 => ?_, lt_trans (h_step_31253 _ ih.1) ih.2⟩
        have : O.valuation (p : S.E) * V (i + k) = 0 := le_antisymm (h_step_18726 ▸ hl) zero_le'
        rcases mul_eq_zero.1 this with h | h
        · exact h_step_8715 h
        · exact ih.1 h
    exact (key a).1 (aux_sym_9899 (i + a) (by omega))
  have hmem : ∀ i, V i ≠ 0 → V i ∈ {γ | O.valuation (p : S.E) ≤ γ ∧ γ ≤ 1 ∧
      ∃ a, (∀ τ ∈ I, τ a = a) ∧ O.valuation a = γ} := fun i h0 =>
    ⟨aux_sym_8976 i h0, (h_step_13577 i).le, R.aux_lem_31132 I hI (hXs i) (h_step_9071 i) (h_step_2296 i)⟩
  have hK := aux_eq_zero_lem_19 V _ h_step_44751 hmem h_step_31253 hz
  set K := h_step_44751.toFinset.card
  have hps := R.aux_le_lem_4323 (hXs K) (h_step_9071 K)
  have h0 : R.aux_sym_18 (X K) = 0 := AuxStruct121.aux_sym_270.aux_eq_zero_lem_856 _ hps.1 hK
  have h := (R.eval_mem_lem_4 (hXs K) (h_step_9071 K)).2
  rw [h0, zero_sub, neg_mem_iff] at h
  rw [← smul_smul]
  exact h

end AuxNs6531

open AuxNs6531 in
theorem aux_lem_27764 : AuxNs6531 := by
  intro hComp h_step_51264 h_step_42901 h_step_21885 h_step_46249 S K _ _ _ _ P hP
  classical
  obtain ⟨S₀, h_step_11691⟩ := hComp S (S.aux_sym_9847 P) (h_step_51264 S K P hP).1
  obtain ⟨G₀, hG₀⟩ := hComp S ⊤ fun _ _ => trivial
  obtain ⟨o, e, he, h_step_19109⟩ := AuxNs3590.AuxStruct13.aux_exists_lem_557 S.homogeneous (0 : S.G.AuxStruct13 S.E)
  obtain ⟨n, f, hn, hfe, hf⟩ := h_step_42901 S K P hP S₀ G₀ h_step_11691 hG₀ o e he h_step_19109
  let B : Finset S.E := (Finset.univ.biUnion fun l => (f l).support.image (f l).coeff) ∪ Finset.univ.image e
  refine ⟨IntermediateField.adjoin S.k (B : Set S.E), insert ((n : S.E)⁻¹) B, ?_, ?_⟩
  · exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  intro O h_step_52168 hT p hp h_step_40064 I hI h_step_44751
  have hB : ∀ b ∈ B, b ∈ O := fun b hb => hT b (Finset.mem_insert_of_mem hb)
  have h_step_32639 : ∀ l, e l ∈ O := fun l =>
    hB _ (Finset.mem_union_right _ (Finset.mem_image_of_mem e (Finset.mem_univ l)))
  have hcoeff : ∀ l m, (f l).coeff m ∈ O := by
    intro l m
    by_cases hm : m ∈ (f l).support
    · exact hB _ (Finset.mem_union_left _
        (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, Finset.mem_image_of_mem _ hm⟩))
    · rw [MvPolynomial.notMem_support_iff.1 hm]
      exact zero_mem O
  haveI := hG₀.2.1
  haveI := h_step_11691.2.1
  set h_step_2443 := (G₀.addSubgroupOf ⊤).index
  set n₀ := (S₀.addSubgroupOf (S.aux_sym_9847 P)).index
  have h_step_22317 : h_step_2443 ≠ 0 := AddSubgroup.FiniteIndex.index_ne_zero
  have hn₀ : n₀ ≠ 0 := AddSubgroup.FiniteIndex.index_ne_zero
  have h_step_40784 : ∀ x, h_step_2443 • x ∈ G₀ := fun x => by
    have h := AddSubgroup.nsmul_index_mem (G₀.addSubgroupOf ⊤) ⟨x, trivial⟩
    rwa [AddSubgroup.mem_addSubgroupOf] at h
  have h_step_50624 : ∀ x ∈ S.aux_sym_9847 P, n₀ • x ∈ S₀ := fun x hx => by
    have h := AddSubgroup.nsmul_index_mem (S₀.addSubgroupOf (S.aux_sym_9847 P)) ⟨x, hx⟩
    rwa [AddSubgroup.mem_addSubgroupOf] at h
  have hle : S₀ ≤ G₀ := fun s hs => by
    obtain ⟨s', -, rfl⟩ := h_step_11691.2.2.1 h_step_2443 h_step_22317 s hs
    exact h_step_40784 s'
  have hunit : O.valuation (n : S.E) = 1 := by
    haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
    have aux_sym_1930 : O.valuation (n : S.E) ≠ 0 := by
      rw [Ne, map_eq_zero]
      exact_mod_cast hn
    have hinv : O.valuation ((n : S.E)⁻¹) ≤ 1 := (O.valuation_le_one_iff _).2 (hT _ (Finset.mem_insert_self _ _))
    rw [map_inv₀] at hinv
    exact le_antisymm (aux_le_lem_10389 O n) ((inv_le_one₀ (zero_lt_iff.2 aux_sym_1930)).1 hinv)
  let C : AuxStruct121 S O :=
    { o, e, aux_sym_9201 := he, fld_1846 := h_step_19109, integral := h_step_32639, add := (h_step_46249 S O h_step_52168).1 o e he h_step_19109 h_step_32639 }
  let R : AuxNs361 S O :=
    { C with n, f, S₀, G₀, n_ne_zero := hn, eval_fld_3 := hfe, coeff_mem := hcoeff, le := hle, retract := hf }
  have hfix : ∀ τ ∈ I, ∀ b ∈ B, τ b = b := fun τ hτ b hb =>
    (mem_fixingSubgroup_iff _).1 (hI τ hτ).1 b (IntermediateField.subset_adjoin _ _ hb)
  have hI' : ∀ τ ∈ I, (∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) ∧ ∀ l, τ (R.e l) = R.e l := by
    intro τ hτ
    refine ⟨fun l m => ?_, fun l => hfix τ hτ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem e (Finset.mem_univ l)))⟩
    by_cases hm : m ∈ (f l).support
    · exact hfix τ hτ _ (Finset.mem_union_left _
        (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, Finset.mem_image_of_mem _ hm⟩))
    · change τ ((f l).coeff m) = (f l).coeff m
      rw [MvPolynomial.notMem_support_iff.1 hm, map_zero]
  obtain ⟨aux_sym_7932, hK⟩ := R.aux_sym_385 hunit p hp h_step_40064 I hI' h_step_44751
  obtain ⟨H, H₁, -, hH₁, -⟩ := h_step_21885 S O h_step_52168
  refine ⟨n * p ^ aux_sym_7932 * (n₀ * h_step_2443), mul_ne_zero (mul_ne_zero hn (pow_ne_zero _ hp.ne_zero)) (mul_ne_zero hn₀ h_step_22317), ?_⟩
  intro u hu hcong h_step_11749
  set w := (n₀ * h_step_2443) • u with hw
  have hwG : w ∈ G₀ := by
    rw [hw, show (n₀ * h_step_2443) • u = h_step_2443 • n₀ • u by rw [smul_smul, Nat.mul_comm h_step_2443 n₀]]
    exact h_step_40784 _
  have hus : R.aux_sym_270 u := AuxStruct121.aux_lem_31300 C hcong
  have hws : R.aux_sym_270 w := (AuxStruct121.aux_sym_270.aux_lem_143 _ hus _).1
  have hm0 : addOrderOf u ≠ 0 := hu.addOrderOf_pos.ne'
  obtain ⟨a, m', h_step_22107, hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 p hp.ne_one
  have hpa : p ^ a • w = 0 := by
    have hy : p ^ a • w ∈ H₁ := H₁.nsmul_mem (H₁.nsmul_mem ((hH₁ u).2 hcong) _) _
    have h_step_27935 : m' • p ^ a • w = 0 := by
      have h0 := addOrderOf_nsmul_eq_zero u
      rw [hm] at h0
      rw [hw, smul_smul, smul_smul, show m' * p ^ a * (n₀ * h_step_2443) = (n₀ * h_step_2443) * (p ^ a * m') by ring, ← smul_smul,
        h0, smul_zero]
    exact (h_step_46249 S O h_step_52168).2 _ m' ((hH₁ _).1 hy) (aux_eq_lem_9859 O hp h_step_40064 h_step_22107) h_step_27935
  have h_step_35803 : ∀ τ ∈ I, S.aux_sym_47 τ w - w ∈ S₀ := fun τ hτ => by
    rw [hw, show (n₀ * h_step_2443) • u = h_step_2443 • n₀ • u by rw [smul_smul, Nat.mul_comm h_step_2443 n₀], map_nsmul, map_nsmul,
      ← nsmul_sub, ← nsmul_sub]
    exact S₀.nsmul_mem (h_step_50624 _ (h_step_11749 τ hτ)) _
  have h := hK w a hwG hws hpa h_step_35803
  rw [show n * p ^ aux_sym_7932 * (n₀ * h_step_2443) = (n * p ^ aux_sym_7932) * (n₀ * h_step_2443) from rfl, ← smul_smul]
  exact h_step_11691.1 h

end AuxNs3019.AuxNs3294
