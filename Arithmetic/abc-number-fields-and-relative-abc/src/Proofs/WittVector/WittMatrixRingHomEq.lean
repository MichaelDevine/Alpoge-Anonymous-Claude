import Proofs.WittVector.WittMatrixZmod21
import Mathlib.RingTheory.WittVector.TeichmullerSeries

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

namespace AuxNs5653

variable {p : ℕ} [Fact p.Prime]

theorem aux_eq_lem_11012 (j : ℕ) (s : aux_sym_7932 p) :
    (frobeniusEquiv (aux_sym_7932 p) p).symm^[j] (s ^ p ^ j) = s := by
  induction j generalizing s with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ', pow_mul, ih, ← frobenius_def,
        frobeniusEquiv_symm_apply_frobenius]

theorem witt_coeff_eq_lem_30 (k j : ℕ) (x : AuxNs265 p) :
    ((WittVector.frobenius : AuxNs265 p →+* AuxNs265 p)^[k] x).coeff j = x.coeff j ^ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul,
                   ← pow_succ]

theorem coeff_eq_of_witt_ring_hom_lem_2 {m D j : ℕ} (hj : j ≤ m) {x z : AuxNs265 p}
    (hx : (WittVector.frobenius : AuxNs265 p →+* AuxNs265 p)^[D + m] x = z) :
    auxDef_13542 D ((frobeniusEquiv (aux_sym_7932 p) p).symm^[j] (z.coeff j)) = x.coeff j ^ p ^ (m - j) := by
  rw [auxDef_13542, RingEquiv.symm_apply_eq, iterateFrobeniusEquiv_apply, iterateFrobenius_def, ← hx,
    witt_coeff_eq_lem_30, ← pow_mul, ← pow_add,
    show D + m = m - j + D + j by omega, pow_add, pow_mul, aux_eq_lem_11012]

theorem zmod_lem_99 {n j : ℕ} (hj : j < n) : (((p : ZMod (p ^ n)) ^ j).val : AuxNs265 p) =
    (p : AuxNs265 p) ^ j := by
  rw [← Nat.cast_pow, ZMod.val_natCast, Nat.mod_eq_of_lt
      (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hj),
    Nat.cast_pow]

theorem aux_lem_6330 [NeZero p] (y : AuxNs265 p) : AuxNs564 (matrixDef_132 y) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have h0 := congrFun h false
  simp [matrixDef_132] at h0

variable [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {ξ : matrixZmodNnrealDef_2 W n}
  {V : Bool → aux_sym_1797 → ZMod (p ^ n)}
  {L : ZMod (p ^ n) → AuxNs5727 W.M}

theorem witt_eventually_exists_of_zmod_lem (hU : wittZmodNnrealDef ξ V L) (a : Unit × Fin n → ℝ≥0)
    (l : List (ZMod (p ^ n) × aux_sym_7932 p)) (y : AuxNs265 p) :
    ∃ c : ℝ, ∀ᶠ D in atTop, aux_sym_7087 (auxDef_4375 (l.map fun q => zmodDef_163 L D q.1 (auxDef_13542 D q.2)).prod • ξ V
        (matrixDef_132 y) a)
      (ξ V (matrixDef_132 (y + (l.map fun q => WittVector.teichmuller p q.2 * (q.1.val : AuxNs265 p)).sum)) a)
          (c / (p : ℝ) ^ D) := by
  induction l generalizing y with
  | nil => exact ⟨0, .of_forall fun D => by simpa using aux_sym_7087.aux_sym_169 _ le_rfl⟩
  | cons q l ih =>
    obtain ⟨c₁, h₁⟩ := ih y
    obtain ⟨c₂, h₂⟩ := hU q.1 q.2 (y + (l.map fun q =>
        WittVector.teichmuller p q.2 * (q.1.val : AuxNs265 p)).sum) a
    refine ⟨c₁ + c₂, ?_⟩
    filter_upwards [h₁, h₂] with D h_step_41229 h_step_1551
    rw [List.map_cons, List.prod_cons, map_mul, mul_smul, List.map_cons, List.sum_cons, add_div,
      show ∀ u v : AuxNs265 p, y + (u + v) = y + v + u from fun u v => by ring]
    exact (h_step_41229.smul _).trans h_step_1551

end AuxNs5653

open AuxNs5653 in
theorem aux_lem_8816 : AuxNs5653 := by
  intro p _ _ W m ζ ξ V L hT hV hU z y a
  set t : ℕ → aux_sym_7932 p := fun j => (frobeniusEquiv (aux_sym_7932 p) p).symm^[j] (z.coeff j) with ht
  obtain ⟨c, hc⟩ := witt_eventually_exists_of_zmod_lem hU a (List.ofFn fun j : Fin (m + 1) =>
      ((p : ZMod (p ^ (m + 1))) ^ (j : ℕ), t j)) y
  have sum_eq : ((List.ofFn fun j : Fin (m + 1) => ((p : ZMod (p ^ (m + 1))) ^ (j : ℕ), t j)).map
      fun q => WittVector.teichmuller p q.2 * (q.1.val : AuxNs265 p)).sum =
      ∑ i ≤ m, WittVector.teichmuller p (t i) * (p : AuxNs265 p) ^ i := by
    rw [List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_def]
    rw [Finset.sum_congr rfl fun (j : Fin (m + 1)) _ => by rw [zmod_lem_99 j.2],
      Fin.sum_univ_eq_sum_range (fun i => WittVector.teichmuller p (t i) * (p : AuxNs265 p) ^ i)]
    exact Finset.sum_congr (by ext i; simp) fun _ _ => rfl
  have aux_sym_6984 : ξ V (matrixDef_132 (y + z)) a =
      ξ V (matrixDef_132 (y + ∑ i ≤ m, WittVector.teichmuller p (t i) * (p : AuxNs265 p) ^ i)) a := by
    refine hT.congr V _ _ a hV (aux_lem_6330 _) fun _ b => ?_
    cases b
    · simp [matrixDef_132]
    · simpa [matrixDef_132, ht] using WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff z m
  refine ⟨c, hc.mono fun D hD x hx => ?_⟩
  rw [aux_sym_6984, ← sum_eq]
  convert hD using 3
  rw [aux_decl_711, List.map_ofFn]
  congr 2
  funext j
  simp only [Function.comp_apply, ht, coeff_eq_of_witt_ring_hom_lem_2 (Nat.lt_succ_iff.1 j.2) hx,
      Nat.add_sub_cancel]

end aux_sym_5167.aux_sym_10058.AuxNs4129

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

variable {p o : ℕ}

private theorem aux_lem_24697 [Fact p.Prime] (ι : ℕ ↪ ℕ) :
    AuxNs2909 (fun ω b => zmodDef_166 (aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o)) (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p o)) 0 b ω) := by
  have h := (aux_lem_18355 (ι := ι) (1 : aux_sym_2902 p o) 2).comp
    (aux_sym_1256.aux_lem_18682 (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (o + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [zmodDef_166, aux_sym_1256.aux_sym_53, Equiv.arrowCongr, finTwoEquiv]

private theorem sum_lem_78 (ι : ℕ ↪ ℕ) (z : ZMod (p ^ (o + 1))) :
    Function.update (fun k : Bool => aux_sym_4243 ι (aux_sym_253 k.toNat : aux_sym_7019 p o)) false
      (aux_sym_4243 ι (∑ k : Bool, (if k then z else 1) • aux_sym_253 k.toNat : aux_sym_7019 p o)) =
      zmodDef_166 (aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o)) (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p o)) z := by
  funext b ω
  simp only [Fintype.sum_bool, aux_sym_4243, aux_sym_1256.aux_lem_32335, aux_sym_1256.aux_eq_lem_4425]
  cases b <;> simp [zmodDef_166, add_comm]

private theorem aux_lem_17328 (z : ZMod (p ^ (o + 1))) :
    aux_decl_292 (aux_sym_253 0 + z • aux_sym_253 1 : aux_sym_7019 p o) (o + 1) =
             aux_sym_251 (∑ k : Bool, (if k then z else 1) • aux_sym_253 k.toNat : aux_sym_7019 p o) := by
  simp [aux_decl_292, aux_sym_251, add_comm]

theorem aux_lem_21548 : auxDef_914 := by
  intro p _ _ W _ D S U lam o hU hI ok ξ ι Ω X φ hφ hξ val
  refine ⟨aux_lem_24697 ι, fun z => ?_⟩
  let i : Bool ↪ ℕ := ⟨Bool.toNat, fun a b h => by cases a <;> cases b <;> simp_all⟩
  obtain ⟨N, hN, up, aux_sym_9054⟩ := hξ.1.2 ι i false (fun k => if k then z else 1) rfl
  have hNX : N = (X.aux_sym_3472 z).map hφ := by
    refine AuxNs5727.ext ?_ ?_
    · rw [up]
      change _ = aux_sym_2222 hφ (X.aux_sym_3472 z).up
      rw [AuxNs2134.aux_eq_lem_12524, aux_sym_2222, val _ (.inl (aux_lem_21026 _ _)), aux_lem_17328]
      rfl
    · rw [aux_sym_9054]
      change _ = aux_sym_2222 hφ (X.aux_sym_3472 z).aux_sym_9054
      rw [AuxNs2134.eq_of_zmod_lem_60, aux_sym_2222, val _ (.inr (aux_lem_33376 _ _))]
      rfl
  rw [← hNX, ← sum_lem_78 ι z]
  exact hN

end aux_sym_5167.aux_sym_10058.AuxNs4129

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

private theorem of_prime_lem_39 {p o : ℕ} [Fact p.Prime] (ι : ℕ ↪ ℕ) :
    AuxNs2909 (fun ω b => zmodDef_166 (aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o)) (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p o)) 0 b ω) := by
  have h := aux_sym_1256.AuxNs2909.comp (aux_lem_18355 (ι := ι) (1 : aux_sym_2902 p o) 2)
    (aux_sym_1256.aux_lem_18682 (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (o + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [zmodDef_166, Equiv.arrowCongr, aux_sym_1256.aux_sym_53] <;> rfl

theorem aux_lem_23246 : auxDef_1200 := by
  intro p _ _ W _ D S U lam o hU hI ok ξ ι Ω X φ hφ hξ hX
  have aux_sym_10764 : ((X.aux_sym_3472 0).map hφ).up = S.G (aux_sym_9676 U) (o + 1) (o + 1) (aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o)) := by
    show aux_sym_2222 hφ (X.aux_sym_3472 0).up = _
    rw [X.aux_eq_lem_12524, zero_smul, add_zero]
    refine (hX _ (.inl (aux_lem_21026 _ _))).trans ?_
    rw [S.aux_eq_lem_9022 (aux_lem_21026 _ _), S.aux_eq_lem_15536 ok.pf aux_lem_29658 le_rfl]
  rw [aux_sym_10764]
  have hE : AuxNs2909 fun ω (_ : Unit) => aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o) ω :=
    aux_sym_1256.AuxNs2909.comp (aux_lem_10788 aux_lem_29658) (aux_sym_1256.aux_lem_18682 (Equiv.funUnique Unit _).symm)
  have h_step_18435 : (fun (α : Unit) ω => ∑ β, (((Matrix.of fun (_ : Unit) (b : Bool) =>
      if b then (0 : ℤ) else 1) α β :
      ℤ) : ZMod (p ^ (o + 1))) * zmodDef_166 (aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o)) (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p o)) 0 β ω) =
      fun _ => aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o) := by
    funext α ω
    simp [zmodDef_166]
  have hframe : AuxNs564 (1 : Matrix Unit Unit (AuxNs265 p)) := by
    refine linearIndependent_unique_iff.2 fun h => ?_
    simpa using congrFun h ()
  have aux_sym_3375 := hξ.2.pull (A := Unit) (σ := Unit)
    (zmodDef_166 (aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o)) (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p o)) 0)
    (Matrix.of fun _ b => if b then 0 else 1) 1 (Pi.single ((), Fin.last o) 1)
        (of_prime_lem_39 ι)
    (by rw [funext fun ω => funext fun α => congrFun (congrFun h_step_18435 α) ω]; exact hE) hframe
  have aux_sym_10077 : (1 : Matrix Unit Unit (AuxNs265 p)) *
      (Matrix.of fun (_ : Unit) (b : Bool) => if b then (0 : ℤ) else 1).map
      (Int.cast : ℤ → AuxNs265 p) = matrixDef_132 0 := by
    ext _ b
    cases b <;> simp [matrixDef_132]
  have hbase : ξ (fun _ : Unit => aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o)) (1 : Matrix Unit Unit (AuxNs265 p))
      (Pi.single ((), Fin.last o) 1) =
      S.G (aux_sym_9676 U) (o + 1) (o + 1) (aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o)) := by
    refine (hξ.2.base _ _ hE).trans ?_
    rw [S.aux_lem_3686 ok.pf hE, Fin.val_last]
  refine hbase.symm.trans ((congrArg (fun Z : Unit → aux_sym_1797 → ZMod (p ^ (o + 1)) =>
    ξ Z (1 : Matrix Unit Unit (AuxNs265 p)) (Pi.single ((), Fin.last o) 1)) h_step_18435.symm).trans
        (aux_sym_3375.trans ?_))
  exact congrArg (fun w : Matrix Unit Bool (AuxNs265 p) =>
    ξ (zmodDef_166 (aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o)) (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p o)) 0) w
        (Pi.single ((), Fin.last o) 1)) aux_sym_10077

end aux_sym_5167.aux_sym_10058.AuxNs4129

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

section Blocks
open aux_sym_4249.aux_sym_1256
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {Dg : AuxNs413 W} [W.IsDense] (S : aux_sym_10109 Dg) {U : Set ℝ}
  {lam : ℝ≥0}
  (ok : AuxNs149 p (aux_sym_9676 U) lam)
include ok

private theorem aux_lem_17748 {m : ℕ} (ι : ℕ ↪ ℕ) (g : aux_sym_1256.auxDef_4947) {a : aux_sym_7019 p m}
    (ha : auxDef_11798 a) {i : ℕ}
    (hi : i ≤ m + 1) : g • S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_decl_292 a i) =
        S.G (aux_sym_9676 U) (m + 1) i (aux_decl_574 g (aux_sym_4243 ι a)) := by
  rw [S.aux_eq_lem_9022 (aux_lem_21026 a i), S.aux_eq_lem_15536 ok.pf ha hi, (S.aux_sym_10068 ok.pf hi).eqv g _ (aux_lem_10788 ha)]

private theorem aux_eq_zero_lem_690 {m m' : ℕ} {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') {N : aux_sym_10453 p m}
    {N' : aux_sym_10453 p m'}
    (hN : AuxNs3625 N) (hN' : AuxNs3625 N') : aux_sym_6129 (S.aux_sym_10683 (aux_sym_9676 U) lam ι N) (S.aux_sym_10683 (aux_sym_9676 U) lam ι' N') = 0 :=
  let ⟨_, _, on⟩ := S.aux_exists_lem_338 ok hN
  let ⟨_, _, aux_sym_10396⟩ := S.aux_exists_lem_338 ok hN'
  aux_sym_1256.eq_zero_of_finset_lem_24 (aux_lem_23406 h _ _ _ _) (S.aux_exists_lem_338 ok hN).1 on aux_sym_10396

variable [NeZero p]

private theorem of_zmod_lem_25 {m n : ℕ} (hm : m < n) {L : aux_sym_1797 → ZMod (p ^ n)}
    (hL : AuxNs2909 fun ω (_ : Unit) => L ω)
    {i : Fin n} (hi : (i : ℕ) ≤ m) : S.G (aux_sym_9676 U) (m + 1) (i + 1) (aux_sym_1256.aux_sym_27 p (m + 1) ∘ L) =
      S.aux_sym_113 (aux_sym_9676 U) n (fun _ : Unit => L) (Pi.single ((), i) 1) := by
  rw [S.aux_lem_3686 ok.pf hL, ← S.aux_eq_lem_2411 (Nat.succ_le_succ hi) hm]

private def zmodDef_225 {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ}
    {E : σ × Bool → aux_sym_1797 → ZMod (p ^ n)}
    (hj : ∀ β, j β < n) (hE : AuxNs2909 fun ω α => E α ω) (ι : σ → ℕ ↪ ℕ) (g : aux_sym_1256.auxDef_4947)
    (sep : ∀ β β' l l', ι β l = ι β' l' → β = β')
    (hg : ∀ β b, aux_decl_574 g (aux_sym_1256.aux_sym_271 (p ^ (j β + 1)) (ι β (Bool.toNat b))) =
        aux_sym_1256.aux_sym_27 p (j β + 1) ∘ E (β, b))
    (Ω : σ → aux_sym_3844.{0} (aux_sym_7932 p)) (X : ∀ β, AuxNs2134 (j β) (Ω β) (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U)))
    (φ : ∀ β, (Ω β).toAuxStruct26.Hom W.M.toAuxStruct26) (hφ : ∀ β, aux_sym_3844.AuxNs2400 (φ β))
    (e : ∀ β N, AuxNs3625 N → aux_sym_3844.aux_decl_926 (φ β) (hφ β Unit) ((X β).ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam (ι β) N) :
    AuxNs338 (S.aux_sym_113 (aux_sym_9676 U) n) (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U)) j E :=
  have val : ∀ β N, AuxNs3625 N → aux_sym_3844.aux_decl_926 ((W.act.hom g).comp (φ β)) (((hφ β).comp (W.fld_1840 g)) Unit)
      ((X β).ζ N) =
      g • S.aux_sym_10683 (aux_sym_9676 U) lam (ι β) N := fun β N hN => by
    rw [← e β N hN]
    rfl
  { Ω := Ω, X := X, φ := fun β => (W.act.hom g).comp (φ β), aux_sym_6360 := fun β => (hφ β).comp (W.fld_1840 g)
    aux_sym_8686 := fun β β' N N' ne hN hN' => by
      rw [val β N hN, val β' N' hN', aux_sym_5245]
      exact aux_eq_zero_lem_690 S ok (fun l l' e => ne (sep _ _ _ _ e)) hN hN'
    zmod_fld_4 := fun β y i hi => by
      rw [val β _ (.inl (aux_lem_21026 _ _)), aux_lem_17748 S ok _ g (of_zmod_lem_17 _) (Nat.succ_le_succ hi),
        ← of_zmod_lem_25 S ok (hj β) (of_zmod_lem_224 hE β y) hi]
      congr 1
      funext ω
      have Z := congrFun (hg β false) ω
      have X := congrFun (hg β true) ω
      simp only [Function.comp_apply, Bool.toNat_false, Bool.toNat_true] at Z X
      simp only [aux_sym_4243, aux_lem_32335, aux_eq_lem_4425, finsupp_eq_lem_8, Function.comp_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul,
        aux_sym_1256.aux_sym_3771 (hj β), aux_sym_1256.aux_sym_6601 (hj β), Z, X]
    aux_sym_10197 := fun β i hi => by
      rw [val β _ (.inl (aux_lem_21026 _ _)), aux_lem_17748 S ok _ g aux_lem_16165 (Nat.succ_le_succ hi),
        ← of_zmod_lem_25 S ok (hj β) (aux_lem_27515 hE β) hi, aux_sym_4243, finsupp_eq_lem_8, ← hg β true, Bool.toNat_true] }

end Blocks

section Action
variable {p : ℕ} [Fact p.Prime]

private theorem aux_lem_6330 (z : AuxNs265 p) : AuxNs564 (matrixDef_132 z) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h false
  simp [matrixDef_132] at this

private theorem aux_lem_14849 {σ : Type} [Fintype σ] [DecidableEq σ] (β : σ) (z : AuxNs265 p) :
    AuxNs564 (matrixDef_179 β z) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h (β, false)
  simp [matrixDef_179] at this

private def aux_sym_357 {σ : Type} [DecidableEq σ] (β : σ) : Matrix Bool (σ × Bool) ℤ :=
  fun b α => if α = (β, b) then 1 else 0

private theorem aux_eq_lem_16020 {σ : Type} [Fintype σ] [DecidableEq σ] (β : σ) (z : AuxNs265 p) :
    matrixDef_132 z * (aux_sym_357 β).map (Int.cast : ℤ → AuxNs265 p) = matrixDef_179 β z := by
  refine Matrix.ext fun u ⟨γ, b⟩ => ?_
  by_cases h : γ = β <;> cases b <;> simp [Matrix.mul_apply, matrixDef_132, matrixDef_179, aux_sym_357, h]

private theorem sum_eq_lem_554 {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} (β : σ)
    (Z : σ × Bool → aux_sym_1797 → ZMod q)
    (b : Bool) (ω : aux_sym_1797) : ∑ α, ((aux_sym_357 β b α : ℤ) : ZMod q) * Z α ω = Z (β, b) ω := by
  simp [aux_sym_357]

end Action

theorem aux_lem_7692 : auxDef_11086 := by
  intro p _ _ W _ Dg S U lam m hU hI ok full agree aux_sym_6569 ξ hξ σ _ _ j hj E hE
  obtain ⟨ι, g, sep, hg⟩ := aux_lem_24768 hj hE
  choose Ω X φ hφ e using fun β => S.aux_eq_lem_5389 hU hI ok (j β) (ι β)
  refine ⟨zmodDef_225 S ok hj hE ι g sep hg Ω X φ hφ e, fun β z => ?_⟩
  obtain ⟨aux_sym_444, h_step_26704⟩ := full (j β)
  obtain ⟨c, hc⟩ := aux_sym_6569 (j β) aux_sym_444 (ι β) (Ω β) (X β) (φ β) (hφ β) h_step_26704 (e β) z
  have aux_sym_5944 : AuxNs2909 fun ω α => aux_sym_1256.aux_sym_27 p (j β + 1) (E α ω) := of_zmod_lem_24 hE fun _ => hj β
  have h_step_16059 : AuxNs2909 fun ω b => aux_sym_1256.aux_sym_27 p (j β + 1) (E (β, b) ω) :=
    aux_sym_5944.comp (aux_sym_1256.aux_lem_30302 (AddMonoidHom.pi fun b : Bool =>
      Pi.evalAddMonoidHom (fun _ : σ × Bool => ZMod (p ^ (j β + 1))) (β, b)) fun c =>
        ⟨fun α => if α.1 = β then c α.2 else 0, funext fun b => by simp⟩)
  have h_step_16316 : ∀ b ω, zmodDef_166 (aux_sym_4243 (ι β) (aux_sym_253 0 : aux_sym_7019 p (j β))) (aux_sym_4243 (ι β) (aux_sym_253 1 : aux_sym_7019 p (j β))) 0 b
      (g.1.symm ω) =
      aux_sym_1256.aux_sym_27 p (j β + 1) (E (β, b) ω) := fun b ω => by
    have := congrFun (hg β b) ω
    cases b <;> simpa [zmodDef_166, aux_sym_4243, aux_sym_1256.finsupp_eq_lem_8] using this
  have hV0 : AuxNs2909 fun ω b => zmodDef_166 (aux_sym_4243 (ι β) (aux_sym_253 0 : aux_sym_7019 p (j β)))
      (aux_sym_4243 (ι β) (aux_sym_253 1 : aux_sym_7019 p (j β))) 0 b ω := by
    convert h_step_16059.aux_decl_574 g⁻¹ using 1
    funext ω b
    simp [← h_step_16316, Equiv.Perm.inv_def]
  have rhs : ξ E (matrixDef_179 β z) (Pi.single ((), ⟨j β, hj β⟩) 1) =
      g • aux_sym_444 (zmodDef_166 (aux_sym_4243 (ι β) (aux_sym_253 0 : aux_sym_7019 p (j β))) (aux_sym_4243 (ι β) (aux_sym_253 1 : aux_sym_7019 p (j β))) 0) (matrixDef_132 z)
        (Pi.single ((), Fin.last (j β)) 1) := by
    calc ξ E (matrixDef_179 β z) (Pi.single ((), ⟨j β, hj β⟩) 1)
        = aux_sym_444 (fun α ω => aux_sym_1256.aux_sym_27 p (j β + 1) (E α ω)) (matrixDef_179 β z)
            (Pi.single ((), Fin.last (j β)) 1) :=
          (agree (j β) (hj β) ξ aux_sym_444 hξ h_step_26704 E (matrixDef_179 β z) hE (aux_lem_14849 β z) trivial).symm
      _ = aux_sym_444 (fun α ω => aux_sym_1256.aux_sym_27 p (j β + 1) (E α ω))
          (matrixDef_132 z * (aux_sym_357 β).map (Int.cast : ℤ → AuxNs265 p))
          (Pi.single ((), Fin.last (j β)) 1) := by rw [aux_eq_lem_16020]
      _ = aux_sym_444 (fun b ω => ∑ α, ((aux_sym_357 β b α : ℤ) : ZMod (p ^ (j β + 1))) * aux_sym_1256.aux_sym_27 p (j β + 1)
          (E α ω))
          (matrixDef_132 z) (Pi.single ((), Fin.last (j β)) 1) :=
          (h_step_26704.2.pull _ _ _ _ aux_sym_5944
              (by convert h_step_16059 using 1; funext ω b; exact sum_eq_lem_554 β
                    (fun α ω => aux_sym_1256.aux_sym_27 p (j β + 1) (E α ω)) b ω) (aux_lem_6330 z)).symm
      _ = aux_sym_444 (fun b => aux_decl_574 g (zmodDef_166 (aux_sym_4243 (ι β) (aux_sym_253 0 : aux_sym_7019 p (j β)))
          (aux_sym_4243 (ι β) (aux_sym_253 1 : aux_sym_7019 p (j β))) 0 b))
          (matrixDef_132 z) (Pi.single ((), Fin.last (j β)) 1) := by
          congr 1
          funext b ω
          exact (sum_eq_lem_554 β (fun α ω => aux_sym_1256.aux_sym_27 p (j β + 1) (E α ω)) b ω).trans
              (h_step_16316 b ω).symm
      _ = _ := (h_step_26704.2.aux_sym_2144 _ _ _ g hV0 (aux_lem_6330 z)).symm
  refine ⟨c, hc.mono fun D hD x hx => ?_⟩
  have aux_sym_3679 := (aux_iff_lem_240 (W.fld_1840 g)).2 (hD x hx)
  rw [aux_eq_lem_3124 (W.fld_1840 g), eq_of_witt_lem_18 _ _ (W.fld_1840 g)] at aux_sym_3679
  beta_reduce
  rw [rhs]
  exact aux_sym_3679

end aux_sym_5167.aux_sym_10058.AuxNs4129

end

end
