import Proofs.MvPolynomial.MvpolyMatrixFinrank33
import Proofs.Measure.MeasureMvpolyPoly23
import Proofs.MvPolynomial.MvpolyPolyMatrix218

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_7188.aux_sym_5292
open Matrix MvPolynomial aux_sym_6671.W.AuxNs3346 aux_sym_6671.aux_sym_7188.K
open W (aux_sym_1830 AuxNs173 AuxNs188 AuxNs292 AuxNs2084)
theorem aux_lem_8179 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) {g a b : ℕ} (_ : g ≤ aux_sym_6930) (_ : a ≤ aux_sym_6930) (_ : b ≤ aux_sym_6930) : aux_sym_4729.aux_sym_5247.aux_sym_5800 (aux_sym_4729.A 12 aux_sym_6930) fun x => (1 + x) * (4 * ((2 * x ^ 2 + 2 * x) ^ a + x + x ^ g) + x) ^ b +
    (x * (x ^ g + x) ^ b + 2 * x ^ 2) := by
  have aux_sym_2364 : ∀ j, aux_sym_4729.aux_sym_5247.aux_sym_5800 (aux_sym_4729.A j aux_sym_6930) fun _ => 4 := fun j => aux_sym_4729.aux_sym_5247.aux_sym_2030 aux_sym_8675 (a := 4) (aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide))
  repeat' first | (with_reducible first | apply aux_sym_4729.aux_sym_5247.aux_decl_77 aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.pm aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.aux_sym_9569 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_sym_9339 aux_sym_8675 | exact aux_sym_2364 _ | exact aux_sym_4729.aux_sym_5247.aux_decl_233 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_decl_287 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_sym_838 aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.aux_sym_2030 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | (apply aux_sym_4729.AuxNs4961.aux_sym_151; assumption) | assumption) | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide)
theorem aux_lem_15963 (aux_sym_1028 : complexDef_243) {n c₁ c₃ c : ℕ} (li : aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun h : W.auxDef_3078 => h n) c₁) {c₂ : ℕ → ℕ} (aux_sym_1168 : ∀ e, aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun h : W.auxDef_3761 => h e) (c₂ e))
    (cl : ∀ e ≤ n, c₂ e ≤ c₃) (hc : ∀ x : ℝ, 2 ≤ x → (1 + x) * (4 * ((2 * x ^ 2 + 2 * x) ^ c₁ + x + x ^ (1 + n ^ 2 + 2 * n)) + x) ^ c₃ +
      (x * (x ^ (1 + n ^ 2 + 2 * n) + x) ^ c₃ + 2 * x ^ 2) ≤ x ^ c) : aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun h : W.AuxNs3175 => h n) c := by
  replace li := fun D => li D
  refine fun D r M w z Δ aux_sym_9054 h_step_50378 E k k' m m' r' a b u S B aux_sym_9577 aux_sym_5270 h_step_45392 h_step_46715 aux_sym_3644 fa fb aux_sym_6253 sp it ⟨I, ib⟩ aux_sym_3389 hS => ?_
  obtain ⟨β, hβ⟩ := (aux_sym_1028 D).1
  obtain ⟨cd, ch⟩ := ex aux_sym_1028 hβ
  have M0 := E.pos.2.1
  have aux_sym_3129 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have en : W.aux_decl_190 D ≤ n := ((Fintype.card_fin _).symm.trans_le (hβ.1.fintype_card_le_finrank.trans_eq (Module.finrank_fin_fun ℂ))).trans aux_sym_9054
  replace cl := cl _ en
  have aux_sym_5944 : ∀ j ≤ (Δ + 2) ^ 2, Δ * M ^ D.n ^ 2 * j ^ W.aux_decl_190 D ≤ (Δ + 2) ^ (1 + n ^ 2 + 2 * n) := fun j l => by
    rw [pow_add, pow_add, pow_one, pow_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega)
      (Nat.pow_le_pow_left aux_sym_9054 2)))) ((Nat.pow_le_pow_left l _).trans (Nat.pow_le_pow_right (by positivity) en))
  generalize 1 + n ^ 2 + 2 * n = g at hc aux_sym_5944
  have d0 : (0 : ℝ) ≤ Δ := Δ.cast_nonneg
  have h0 : (Δ + 2) * ((Δ + 2) ^ g + (Δ + 2)) ^ c₃ + 2 * (Δ + 2) ^ 2 ≤ (Δ + 2) ^ c := by
    exact_mod_cast (le_add_of_nonneg_left (by positivity)).trans (hc (Δ + 2) (by linarith))
  have h1 := (le_add_of_nonneg_right (by positivity)).trans (hc (Δ + B + 2) (by linarith))
  have aux_sym_1703 : (Δ + 2 : ℝ) ≤ Δ + B + 2 := by linarith
  have h_step_2207 : B ≤ Δ + B + 2 := by linarith
  generalize Δ + B + 2 = T at h1 aux_sym_1703 h_step_2207 ⊢
  have aux_sym_8380 : 0 ≤ T := aux_sym_9577.trans h_step_2207
  have aux_sym_4812 : (((Δ + 2) ^ g : ℕ) : ℝ) ≤ T ^ g := by push_cast; gcongr
  have aux_sym_2730 : k * k' + 1 ≤ (Δ + 2) ^ 2 := by have := Nat.mul_le_mul (show k ≤ Δ by omega) (show k' ≤ Δ by omega); nlinarith
  have aux_sym_4002 : ∀ l, D.AuxStruct153 M (k * k') (u · l) := fun l => (sp _).2 ⟨Pi.single l 1, by simp⟩
  have h_step_16535 : (r' : ℝ) ≤ T ^ g := (Nat.cast_le.2 ((E.dim M _ r' (fun l y => u y l) M0 aux_sym_4002 aux_sym_6253).trans (aux_sym_5944 _ aux_sym_2730))).trans aux_sym_4812
  have p1 : 0 ≤ (2 * T ^ 2 + 2 * T) ^ c₁ := by positivity
  have p2 : 0 ≤ T ^ g := by positivity
  have line : ∀ k₁ k₂ m (a : _ → Fin m → ℂ), k₂ * k₁ = k * k' → k₂ + m ≤ Δ → (∀ i, D.AuxStruct153 M k₁ (a · i)) → (∀ y ∈ D.X, a y ≠ 0) →
      (∀ y ∈ S, AuxNs173 B (a y)) → ∃ (l : ℂ) (α : Fin m → Fin r' → ℂ), l ≠ 0 ∧ (∀ j i, aux_sym_1830 ((2 * T ^ 2 + 2 * T) ^ c₁) (α j i)) ∧
        ∀ y ∈ D.X, ∀ j, l * a y j ^ k₂ = α j ⬝ᵥ u y := fun k₁ k₂ m a e l fa a0 hp => by
    have n : ∀ y ∈ D.X, (fun j => a y j ^ k₂) ≠ 0 := fun y v z => a0 y v (funext fun j => (pow_eq_zero_iff'.1 (congrFun z j)).1)
    have l : (k₂ + m : ℝ) ≤ Δ := by exact_mod_cast l
    have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
    have m1 : (0 : ℝ) ≤ k₂ := k₂.cast_nonneg
    obtain ⟨c, α, c0, h, q⟩ := li D r M w z Δ aux_sym_9054 h_step_50378 E _ r' m u (fun y j => a y j ^ k₂) (fun y j => a y j ^ k₂) (k * k') S (T * T) (by positivity)
      ⟨aux_sym_3644.1, fun j v => aux_sym_3644.2 j (by omega)⟩ aux_sym_4002 aux_sym_6253 (fun j => ⟨e ▸ aux_sym_7250 (fa j) k₂, (sp _).1 (e ▸ aux_sym_7250 (fa j) k₂)⟩)
      (fun y v => ⟨n y v, 1, (one_smul _ _).symm⟩) ⟨_, aux_sym_3129, n _ aux_sym_3129⟩ fun y v => ⟨(hS y v).2.2.imp_right (.imp fun _ h => h.imp_right fun h i =>
        W.aux_sym_3091.mono (h i) (by nlinarith)), fun z => ⟨z, (hp y v).2.elim fun s h => ⟨s ^ k₂, pow_ne_zero _ h.1, fun i =>
          W.aux_sym_3091.mono (mul_pow s _ _ ▸ W.aux_sym_3091.pow (h.2 i) k₂) (mul_le_mul (by linarith) h_step_2207 aux_sym_9577 aux_sym_8380)⟩⟩⟩
    have : ((k * k' : ℕ) : ℝ) ≤ T ^ 2 := (Nat.cast_le.2 (Nat.le_of_succ_le aux_sym_2730)).trans (by push_cast; gcongr)
    exact ⟨c, α, c0, fun j i => W.aux_sym_3091.mono (h j i) (pow_le_pow_left₀ (by positivity) (by linarith [pow_two T]) _), q⟩
  obtain ⟨l, γ, aux_sym_7933, hγ, eγ⟩ := line k' k m' b rfl (by omega) fb aux_sym_3389 fun y v => (hS y v).2.1
  obtain ⟨l', α, h_step_44865, hα, eα⟩ := line k k' m a (mul_comm _ _) (by omega) fa (fun y v z => aux_sym_3389 y v (funext fun j => (pow_eq_zero_iff'.1
    (aux_eq_zero_lem_163 (of_complex_lem_889 (fun i => (it i).1) aux_sym_7933 fun y v => eγ y v j) h_step_45392 v z)).1)) fun y v => (hS y v).1
  obtain ⟨ρ, h_step_54755⟩ := IsAlgClosed.exists_pow_nat_eq (l' / l) h_step_45392
  have eα : ∀ y ∈ D.X, ∀ j, l * (ρ • a y) j ^ k' = α j ⬝ᵥ u y := fun y v j => by
    rw [← eα y v, Pi.smul_apply, smul_eq_mul, mul_pow, h_step_54755]; field_simp
  have ia := fun i => of_complex_lem_115 (it i).1 (ρ := ρ) fun z => div_ne_zero h_step_44865 aux_sym_7933 (by rw [← h_step_54755, z, zero_pow h_step_45392.ne'])
  have fa : ∀ i, D.AuxStruct153 M k fun y => (ρ • a y) i := fun i => of_complex_lem_757 ρ (fa i)
  generalize (2 * T ^ 2 + 2 * T) ^ c₁ = V at p1 h1 hα hγ
  have aux_sym_8482 : ∀ k k' m (f : _ → ℂ) (b : _ → Fin m → ℂ) α (γ : Fin m → Fin r' → ℂ), 0 < k → 0 < k' → k + k' + m ≤ Δ → D.AuxStruct153 M (k' * k) f →
      (∀ j, D.AuxStruct153 M k' (b · j)) → (∀ i, W.Int D.X Set.univ k (u · i) b) → (∃ I : Fin (W.aux_decl_190 D + 1) → _, AuxNs292 D.X fun y => b y ∘ I) →
      (∀ i, aux_sym_1830 V (α i)) → (∀ j i, aux_sym_1830 V (γ j i)) → (∀ y ∈ D.X, l * f y = α ⬝ᵥ u y) → (∀ y ∈ D.X, ∀ j, l * b y j ^ k = γ j ⬝ᵥ u y) →
      ∃ d, d ≠ 0 ∧ aux_sym_1830 ((4 * (V + T + T ^ g) + T) ^ c₃) d ∧ AuxNs188 D.X ((4 * (V + T + T ^ g) + T) ^ c₃) k (fun y => d * f y) b :=
    fun k k' m f b α γ aux_sym_5270 h_step_45392 h_step_46715 aux_sym_5926 fb it ib hα hγ eα eγ => by
    obtain ⟨d, h_step_42966, h, h'⟩ := aux_sym_1168 _ _ _ D.X f b k ((Δ + 2) ^ g) (r' + (V + B)) (by positivity) (ch.aux_sym_10448 E M0 h_step_45392 (by
      rintro (_ | o); exacts [aux_sym_5926, (mul_one k').symm ▸ fb o]) aux_sym_3644 (le_trans (Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right (by omega) cl))) (le_self_add.trans h0)) (fun y v => by
      obtain ⟨s, s0, hs⟩ := (hS y v).2.2.2
      obtain ⟨t, aux_sym_4369⟩ := IsAlgClosed.exists_pow_nat_eq (s * l) aux_sym_5270
      have q : ∀ x α, (∀ i, aux_sym_1830 V (α i)) → l * x = α ⬝ᵥ u y → aux_sym_1830 (r' + (V + B)) (t ^ k * x) := fun x α h e => by
        rw [aux_sym_4369, mul_assoc, e, ← smul_eq_mul, ← dotProduct_smul]; exact aux_sym_8736.aux_decl_262 h hs
      refine ⟨t, fun z => mul_ne_zero s0 aux_sym_7933 (by rw [← aux_sym_4369, z, zero_pow aux_sym_5270.ne']), ?_⟩
      rintro (_ | o)
      exacts [q _ _ hα (eα y (aux_sym_3644.1 v)), aux_sym_8736.aux_sym_196 aux_sym_5270 (by positivity) (by simpa [mul_pow] using q _ _ (hγ o) (eγ y (aux_sym_3644.1 v) o))])
      (aux_sym_5944 _ (by nlinarith))) ib (of_complex_lem_889 it aux_sym_7933 eα)
    have h_step_46715 : (k + k' + m : ℝ) ≤ Δ := by exact_mod_cast h_step_46715
    have le := (pow_le_pow_left₀ (by positivity) (show (((Δ + 2) ^ g : ℕ) : ℝ) + k + Fintype.card (Fin m) + (r' + (V + B)) + 2 ≤
      4 * (V + T + T ^ g) + T by rw [Fintype.card_fin]; linarith [k'.cast_nonneg (α := ℝ)]) (c₂ (W.aux_decl_190 D))).trans (pow_le_pow_right₀ (by linarith) cl)
    exact ⟨d, h_step_42966, W.aux_sym_3091.mono h le, aux_lem_33095 h' le⟩
  choose d n1 h2 h3 using fun i => aux_sym_8482 k k' m' _ b _ γ aux_sym_5270 h_step_45392 (by omega) (aux_sym_7250 (fa i) k') fb (fun i => (it i).2) ⟨I, ib⟩ (hα i) hγ
    (fun y v => eα y v i) eγ
  have aux_sym_403 : ∀ o, D.AuxStruct153 M (k * Sum.elim (1 : Fin m → ℕ) (fun _ => k') o) fun y => Sum.elim (ρ • a y) (fun j => (b y ∘ I) j ^ k) o := by
    rintro (o | o); exacts [(mul_one k).symm ▸ fa o, aux_sym_7250 (fb _) k]
  choose d' aux_sym_6544 h4 h5 using fun j => aux_sym_8482 k' k m _ (fun y => ρ • a y) _ α h_step_45392 aux_sym_5270 (by omega) (aux_sym_7250 (fb j) k) fa ia (aux_sym_294 aux_sym_5270 h_step_45392 ⟨_, aux_sym_3129⟩
    (fun j j' P P' p p' e => ch.aux_sym_10829 (eval_of_mvpoly_complex_lem aux_sym_403 p).1.1 (eval_of_mvpoly_complex_lem aux_sym_403 p').1.1 fun y v => (map_mul _ _ _).symm.trans (e y v)) ib
      fun j => of_complex_lem_889 ia aux_sym_7933 fun y v => eγ y v (I j)) (hγ j) hα (fun y v => eγ y v j) eα
  have aux_sym_7338 : 0 ≤ (4 * (V + T + T ^ g) + T) ^ c₃ := by positivity
  have h_step_46715 : (m + m' : ℝ) ≤ Δ := by exact_mod_cast (by omega : m + m' ≤ Δ)
  have sc := fun κ [Fintype κ] k a f => @aux_sym_226 _ κ D.X k a f _ _ _ (Sum.elim d d') _ T aux_sym_7338 (by simp; linarith) (by rintro (o | o); exacts [h2 o, h4 o])
  rw [add_mul, one_mul] at h1
  exact ⟨_, ρ, Finset.prod_ne_zero_iff.2 (by rintro (o | o) -; exacts [n1 o, aux_sym_6544 o]), W.aux_sym_3091.mono (sc _ 0 b 0).1 (by linarith),
    fun i => aux_lem_33095 ((sc _ _ _ _).2 (.inl i) (h3 i)) h1, fun j => aux_lem_33095 ((sc _ _ _ _).2 (.inr j) (h5 j)) h1⟩
theorem aux_le_lem_3557 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (aux_sym_1028 : complexDef_243) {n : ℕ} (h : n ≤ aux_sym_6930) : ∃ c ≤ aux_sym_4729.A 18 aux_sym_6930, aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun h : W.AuxNs3175 => h n) c := by
  obtain ⟨c₁, a, li⟩ := aux_le_lem_4669 aux_sym_8675 aux_sym_1028 h
  have g : 1 + n ^ 2 + 2 * n ≤ aux_sym_4729.A 5 aux_sym_6930 := by clear a li; repeat' first | (with_reducible first | apply aux_sym_4729.aux_sym_5247.aux_decl_77 aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.pm aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.aux_sym_9569 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_sym_9339 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_decl_233 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_decl_287 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_sym_838 aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.aux_sym_2030 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | (apply aux_sym_4729.AuxNs4961.aux_sym_151; assumption) | assumption) | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide)
  exact (aux_sym_4729.aux_sym_5247.aux_decl_311 (j := 13) (k := 5) (aux_sym_4729.aux_sym_5247.aux_sym_4631 (aux_sym_4729.AuxNs4961.aux_sym_7269 aux_sym_8675) (aux_lem_8179 (aux_sym_4729.AuxNs4961.aux_sym_7269 aux_sym_8675) g a le_rfl))).imp fun c p => ⟨p.1, aux_lem_15963 aux_sym_1028 li W.AuxNs3346.aux_lem_27626
    (fun e l => by have := l.trans h; clear p g a li; repeat' first | (with_reducible first | apply aux_sym_4729.aux_sym_5247.aux_decl_77 aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.pm aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.aux_sym_9569 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_sym_9339 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_decl_233 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_decl_287 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_sym_838 aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.aux_sym_2030 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | (apply aux_sym_4729.AuxNs4961.aux_sym_151; assumption) | assumption) | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide)) p.2⟩
end aux_sym_6671.aux_sym_7188.aux_sym_5292
