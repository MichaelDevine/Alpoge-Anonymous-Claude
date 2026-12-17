import Proofs.NumberField.NumberFieldEnnrealNnreal7

open scoped NNReal ENNReal BigOperators
open Polynomial
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs6017
open AuxStruct26 AuxStruct26.Sub aux_sym_223 aux_sym_10033 AuxNs4651

variable (A : AuxStruct6) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem aux_sym_6195 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.B.aux_sym_2528 ℓ S).map t ≤ A.B.aux_sym_2528 ℓ (S.map (aux_sym_9362 A.F t)) := by
  have h := A.B.matrix_fld_13 ℓ (aux_sym_9362 (𝓞 A.F) t) S
  rwa [A.B.matrix_fld_17, show aux_sym_137 (aux_sym_9362 (𝓞 A.F) t) = aux_sym_9362 A.F t by ext k i; simp [aux_sym_137, aux_sym_9362]] at h

theorem aux_eq_lem_9487 : A.B.aux_sym_2528 ℓ (⊤ : A.M.Sub ι) = (A.aux_sym_68 ℓ).T.o.pow ι :=
  AuxNs2181.aux_eq_lem_7948 (A.B.fld_288 ℓ ⊤).1 AuxNs2181.aux_lem_29874 (A.B.fld_288 ℓ ⊤).1.2.1 (by
    rw [(A.B.fld_288 ℓ ⊤).2, AuxNs2181.card_eq_lem_178, aux_sym_3844.aux_eq_lem_930, A.aux_sym_127, mul_one])

theorem of_matrix_finset_lem_6 {J : Type} (s : Finset J) (t : J → Matrix κ ι ℤ) (S : J → A.M.Sub κ) :
    A.B.aux_sym_2528 ℓ (s.inf fun j => (S j).aux_sym_254 (aux_sym_9362 A.F (t j))) =
      (A.aux_sym_68 ℓ).T.o.pow ι ⊓ s.inf fun j => (A.B.aux_sym_2528 ℓ (S j)).aux_sym_254 (t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_eq_lem_9487 A ℓ
  | insert j s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_comm, A.B.aux_sym_4424, ih, inf_assoc, inf_comm (s.inf _)]

open Classical in
theorem finset_lem_87 (U : ι → A.M.Sub Unit) : A.B.aux_sym_2528 ℓ (aux_sym_10033.aux_sym_3244 U) =
    Finset.univ.inf fun j => (A.B.aux_sym_2528 ℓ (U j)).aux_sym_254 fun (_ : Unit) i => if i = j then 1 else 0 := by
  have h := of_matrix_finset_lem_6 A ℓ Finset.univ (fun j : ι => matrixDef_26 ℤ fun _ : Unit => j) U
  simp only [show ∀ j : ι, aux_sym_9362 A.F (matrixDef_26 ℤ fun _ : Unit => j) = matrixDef_26 A.F fun _ : Unit => j from
    fun j => eq_of_ring_hom_lem_13 (Int.castRingHom A.F) _] at h
  rw [show aux_sym_10033.aux_sym_3244 U = Finset.univ.inf fun j => (U j).aux_sym_254 (matrixDef_26 A.F fun _ : Unit => j) from
    (Finset.inf_univ_eq_iInf _).symm, h]
  refine inf_eq_right.2 fun x hx => aux_lem_614.2 fun j => ?_
  have := (A.B.fld_288 ℓ (U j)).1.2.1 (aux_iff_lem_77.1 (iff_of_finset_lem_65.1 hx j (Finset.mem_univ j)))
  rwa [aux_eq_lem_16223] at this

theorem aux_ne_lem_227 {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.B.auxDef_10820 t S ≠ ∞) : A.B.matrixEnnrealNnrealDef_2 ℓ t S ≠ ∞ := by
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])

theorem aux_eq_lem_6986 (u : ℤ) (e : ℕ) : aux_sym_9362 A.F (ev u e) = aux_sym_8762 ((u : A.F), 1) e := by
  ext k i
  simp [aux_sym_8762]

theorem aux_eq_lem_5640 (n : ℕ) : aux_sym_9362 A.F (shift n) = polyMatrixCoeffDef_3 X n n := by
  ext r i
  simp [poly_eq_lem_78]

theorem aux_eq_lem_13288 (n e : ℕ) : aux_sym_9362 A.F (trunc ℤ n e) = trunc A.F n e := by
  ext r i
  simp [trunc]

variable {A ℓ} {u : ℤ} (hu : u ≠ 0) {e n : ℕ}
include hu

theorem aux_le_lem_2621 (Γ : A.M.Sub (Fin e))
    (hlg : aux_sym_3844.aux_sym_6360 (Γ.map (aux_sym_9362 A.F (ev u e))) = aux_sym_3844.aux_sym_6360 (Γ.map (aux_sym_9362 A.F (ev 0 e)))) (n : ℕ) :
    (A.aux_sym_68 ℓ).T.rel (A.B.aux_sym_2528 ℓ (Γ.map (aux_sym_9362 A.F (ev u e)))) ((A.B.aux_sym_2528 ℓ Γ).map (ev u e) ⊔
      (A.aux_sym_68 ℓ).T.aux_sym_9569 (n * padicValInt ℓ u) (A.B.aux_sym_2528 ℓ (Γ.map (aux_sym_9362 A.F (ev u e))))) ≤
      n * A.B.matrixEnnrealNnrealDef_2 ℓ (ev 0 e) Γ := by
  have hΓ := (A.B.fld_288 ℓ Γ).1
  refine (aux_le_lem_157 (A.B.fld_288 ℓ _).1.1 ((A.aux_sym_68 ℓ).T.matrix_fld_28 _ _ hΓ.1) (Nat.cast_nonneg _) n).trans
    (mul_le_mul_right ?_ _)
  rw [aux_eq_lem_14532 (A.B.fld_288 ℓ _).1 (A.B.fld_288 ℓ (Γ.map (aux_sym_9362 A.F (ev 0 e)))).1
    (by rw [(A.B.fld_288 ℓ _).2, (A.B.fld_288 ℓ _).2, hlg]) (aux_sym_6195 A ℓ _ Γ) (aux_sym_6195 A ℓ _ Γ)
    (Nat.cast_nonneg _)
    (le_antisymm (sup_le (le_of_matrix_lem_61 (A.B.aux_sym_3447 ℓ) hu (aux_lem_26017 u) hΓ.2.1) le_sup_right)
      (sup_le (le_of_matrix_lem_61 (A.B.aux_sym_3447 ℓ) hu (fun k i => dvd_sub_comm.1 (aux_lem_26017 u k i)) hΓ.2.1)
        le_sup_right))]
  exact (A.aux_sym_68 ℓ).T.aux_le_lem_9646 _ le_sup_left

theorem aux_le_lem_1584 {Γ : A.M.Sub (Fin e)} {H : A.M.Sub (Fin n)} (aux_sym_5952 : Γ.map (aux_sym_9362 A.F (trunc ℤ n e)) ≤ H) :
    (A.B.aux_sym_2528 ℓ Γ).map (ev u e) ≤ (A.B.aux_sym_2528 ℓ H).map (ev u n) ⊔
      (A.aux_sym_68 ℓ).T.aux_sym_9569 (n * padicValInt ℓ u) ((A.aux_sym_68 ℓ).T.o.pow Unit) := by
  rw [← aux_eq_lem_13016]
  refine (le_of_matrix_lem_61 (A.B.aux_sym_3447 ℓ) (pow_ne_zero n hu) (aux_lem_23605 u n)
    (A.B.fld_288 ℓ Γ).1.2.1).trans (sup_le_sup_right ?_ _)
  rw [← Sub.aux_eq_lem_195]
  exact aux_lem_91 _ ((aux_sym_6195 A ℓ _ Γ).trans ((A.B.aux_sym_2528 ℓ).mono aux_sym_5952))

variable {U : ℕ → A.M.Sub Unit} (mono : Monotone U) (top : U n = ⊤) {𝔫 : (A.aux_sym_68 ℓ).T.Sub Unit}
  (h_step_32601 : ∀ i : ℕ, (A.aux_sym_68 ℓ).T.aux_sym_9569 (i * padicValInt ℓ u) (A.B.aux_sym_2528 ℓ (U i)) ≤ 𝔫)
include mono top h_step_32601

theorem ennreal_le_lem_2 {H : A.M.Sub (Fin n)} (hN : H.map (aux_sym_9362 A.F (shift n)) ≤ H) :
    (A.aux_sym_68 ℓ).T.rel ((A.B.aux_sym_2528 ℓ H).map (ev u n)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * aux_sym_3844.aux_sym_6360 (M := A.M) (H ⊓ aux_sym_3244 fun j : Fin n => U j)) ≤
      ENNReal.ofReal (padicValInt ℓ u * aux_sym_3844.aux_sym_6360 H) := by
  set F : ℕ → A.M.Sub (Fin n) := fun i => H ⊓ aux_sym_3244 fun j : Fin n => U (j + i) with hF
  have last : F n = H := by
    have : (fun j : Fin n => U (j + n)) = fun _ => ⊤ :=
      funext fun j => top_unique (top ▸ mono (Nat.le_add_left n j))
    simp only [hF, this, aux_eq_lem_13467, inf_top_eq]
  have low : (A.aux_sym_68 ℓ).T.aux_sym_9569 (padicValInt ℓ (u ^ n)) ((A.aux_sym_68 ℓ).T.o.pow Unit) ≤ 𝔫 := by
    rw [aux_eq_lem_13016, ← aux_eq_lem_9487 A ℓ, ← top]
    exact h_step_32601 n
  have h := ennreal_le_lem_18 (H := fun i => A.B.aux_sym_2528 ℓ (F i)) (Z := 𝔫.aux_sym_254 (ev u n)) (q := padicValInt ℓ u)
    (fun i => (A.B.fld_288 ℓ _).1)
    (fun i => (A.B.aux_sym_2528 ℓ).mono (inf_le_inf_left H (aux_le_lem_1151 fun j => mono (by omega)))) ?_ (Nat.cast_nonneg _)
    (fun i => ?_) n
  · rwa [(A.B.fld_288 ℓ _).2, (A.B.fld_288 ℓ _).2, last, ← AuxStruct318.eq_of_matrix_lem_12] at h
  · refine ((A.B.aux_sym_2528 ℓ).mono inf_le_right).trans (iff_of_matrix_lem_7.1 ?_)
    rw [finset_lem_87]
    refine finset_le_of_matrix_lem _ _ fun j => ?_
    rw [aux_eq_lem_10329, A.B.aux_sym_3447 ℓ _ (A.B.fld_288 ℓ _).1.1 _ (pow_ne_zero _ hu), aux_eq_lem_13016]
    exact h_step_32601 j
  · have pure := (A.B.fld_288 ℓ (F (i + 1))).1
    rw [← A.B.aux_sym_3447 ℓ _ pure.1 u hu, ← add_sub_cancel (shift n) (u • 1)]
    refine (le_of_matrix_lem _ _ _).trans (sup_le_sup ((aux_sym_6195 A ℓ _ _).trans ((A.B.aux_sym_2528 ℓ).mono ?_)) (iff_of_matrix_lem_7.1 ?_))
    · refine (le_of_matrix_lem_2 _ _ _).trans (inf_le_inf hN ?_)
      rw [aux_eq_lem_5640]
      exact aux_le_lem_226 U n i
    · rw [Sub.aux_eq_lem_195]
      refine (le_of_matrix_lem_61 (A.B.aux_sym_3447 ℓ) (pow_ne_zero n hu) (matrix_lem_46 u) pure.2.1).trans ?_
      rwa [matrix_eq_lem_244, bot_sup_eq]

theorem ennreal_le_lem_27 {Γ : A.M.Sub (Fin e)}
    (hlg : aux_sym_3844.aux_sym_6360 (Γ.map (aux_sym_9362 A.F (ev u e))) = aux_sym_3844.aux_sym_6360 (Γ.map (aux_sym_9362 A.F (ev 0 e))))
    {H : A.M.Sub (Fin n)} (aux_sym_5952 : Γ.map (aux_sym_9362 A.F (trunc ℤ n e)) ≤ H) (hN : H.map (aux_sym_9362 A.F (shift n)) ≤ H) :
    (A.aux_sym_68 ℓ).T.rel (A.B.aux_sym_2528 ℓ (Γ.map (aux_sym_9362 A.F (ev u e)))) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * aux_sym_3844.aux_sym_6360 (M := A.M) (H ⊓ aux_sym_3244 fun j : Fin n => U j)) ≤
      n * A.B.matrixEnnrealNnrealDef_2 ℓ (ev 0 e) Γ + ENNReal.ofReal (padicValInt ℓ u * aux_sym_3844.aux_sym_6360 H) := by
  have low : (A.aux_sym_68 ℓ).T.aux_sym_9569 (n * padicValInt ℓ u) ((A.aux_sym_68 ℓ).T.o.pow Unit) ≤ 𝔫 := by
    rw [← aux_eq_lem_9487 A ℓ, ← top]
    exact h_step_32601 n
  have pure := (A.B.fld_288 ℓ (Γ.map (aux_sym_9362 A.F (ev u e)))).1
  have mid : (A.B.aux_sym_2528 ℓ Γ).map (ev u e) ⊔
      (A.aux_sym_68 ℓ).T.aux_sym_9569 (n * padicValInt ℓ u) (A.B.aux_sym_2528 ℓ (Γ.map (aux_sym_9362 A.F (ev u e)))) ≤
      (A.aux_sym_68 ℓ).T.aux_sym_9569 (n * padicValInt ℓ u) ((A.aux_sym_68 ℓ).T.o.pow Unit) ⊔ (A.B.aux_sym_2528 ℓ H).map (ev u n) :=
    sup_le ((aux_le_lem_1584 hu aux_sym_5952).trans_eq (sup_comm _ _))
      (((aux_sym_4375 _ pure.1 aux_mem_lem_2553).2 pure.2.1).trans le_sup_left)
  have h₂ := (A.aux_sym_68 ℓ).T.aux_le_lem_5168 mid 𝔫
  rw [AuxStruct318.aux_eq_lem_8750 _ low] at h₂
  refine (add_le_add (((A.aux_sym_68 ℓ).T.aux_le_lem_7259 _ _ 𝔫).trans
    (add_le_add (aux_le_lem_2621 hu Γ hlg n) h₂)) le_rfl).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl (ennreal_le_lem_2 hu mono top h_step_32601 hN)

omit hu mono top h_step_32601

variable {k : ℕ} (E : A.B.AuxNs3693 k)

theorem aux_lem_26930 (e : ℕ) : A.B.toAuxStruct53.AuxNs457 (E.aux_decl_973 e) :=
  (E.aux_lem_23312 (fun v => (E.fin v).2) e e).2

theorem aux_le_lem_2640 (e n : ℕ) : (E.aux_decl_973 e).map (aux_sym_9362 A.F (trunc ℤ n e)) ≤ (E.aux_sym_7152 e).aux_sym_3864 1 n := by
  refine le_iSup_of_le e ?_
  rw [matrix_eq_lem_212, aux_lem_27450, aux_eq_lem_13288]
  exact aux_lem_91 _ (E.aux_le_lem_2179 le_rfl)

theorem aux_eq_lem_6395 {u : ℤ} (h : E.aux_sym_10349 ((u : A.F), 1)) (e : ℕ) :
    aux_sym_3844.aux_sym_6360 ((E.aux_decl_973 e).map (aux_sym_9362 A.F (ev u e))) = E.aux_sym_7793 e := by
  rw [aux_eq_lem_6986]
  exact E.aux_eq_lem_6395 h e

end AuxNs6017

open AuxNs6017 AuxNs4651 aux_sym_10033 in
theorem aux_decl_854 : AuxNs6017 := by
  intro A k E ℓ u z R h₀ hu hoff fin hz e
  have det : (1 : Matrix (Fin 2) (Fin 2) A.F).det ≠ 0 := by simp
  have key := AuxNs6017.ennreal_le_lem_27 (ℓ := ℓ) hu (n := 2 * R) (U := fun i => z.step (R - i))
    (fun i j h => z.anti (sub_le_sub_left (Nat.cast_le.2 h) _))
    (by rw [← hz.2.1]; congr 1; push_cast; ring)
    (𝔫 := (A.aux_sym_68 ℓ).T.aux_sym_9569 (R * (padicValInt ℓ u : ℝ≥0)) ((A.aux_sym_68 ℓ).fld_2693 ((padicValInt ℓ u : ℝ≥0) • z)).pt.1)
    (fun i => by rw [A.B.fld_2772]; exact le_of_nnreal_lem_7 (A.aux_sym_68 ℓ) fin.1 (padicValInt ℓ u) R i)
    (Γ := E.aux_decl_973 e) (by rw [AuxNs6017.aux_eq_lem_6395 E hoff, AuxNs6017.aux_eq_lem_6395 E (by exact_mod_cast h₀)])
    (AuxNs6017.aux_le_lem_2640 E e _)
    (by rw [AuxNs6017.aux_eq_lem_5640]; exact (E.aux_sym_7152 e).aux_lem_29262 det _ _)
  have h_step_53941 := AuxNs6017.aux_ne_lem_227 A ℓ (A.dg.summable (ev 0 e) _ (AuxNs6017.aux_lem_26930 E e))
  have pos : ∀ {n : ℕ} (S : A.M.Sub (Fin n)), 0 ≤ padicValInt ℓ u * aux_sym_3844.aux_sym_6360 S := fun S =>
    mul_nonneg (Nat.cast_nonneg _) (aux_sym_3844.aux_le_lem_9167 S)
  have aux_sym_618 := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top (2 * R)) h_step_53941,
    ENNReal.ofReal_ne_top (r := padicValInt ℓ u * aux_sym_3844.aux_sym_6360 ((E.aux_sym_7152 e).aux_sym_3864 1 (2 * R)))⟩
  have aux_sym_4918 := ENNReal.toReal_mono aux_sym_618 key
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top aux_sym_618 (le_self_add.trans key)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (ENNReal.add_ne_top.1 aux_sym_618).1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (pos _),
    ENNReal.toReal_ofReal (pos _), ENNReal.toReal_mul, ENNReal.toReal_natCast, AuxNs4727.aux_eq_lem_8157 _ det,
    E.aux_eq_lem_9195] at aux_sym_4918
  have low := le_of_nnreal_lem_15 (A.aux_sym_68 ℓ) (A.B.fld_288 ℓ ((E.aux_decl_973 e).map (aux_sym_9362 A.F (ev u e)))).1 z (padicValInt ℓ u) R
  rw [(A.B.fld_288 ℓ _).2, AuxNs6017.aux_eq_lem_6395 E hoff] at low
  rw [AuxNs4727.matrixDef_241, aux_sym_640, E.aux_eq_lem_9195, AuxNs4244.aux_sym_7820]
  push_cast at aux_sym_4918 low
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
