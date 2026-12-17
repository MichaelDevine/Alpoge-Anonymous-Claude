import Proofs.Integration.IntegralIntermediateFieldNumberField
import Proofs.MvPolynomial.MvpolyFinsetCoeff17

noncomputable section

namespace aux_sym_5167.aux_sym_7037

open AuxNs6225 AuxNs6225.AuxNs9 Module NumberField AuxNs5946 MvPolynomial
open scoped Classical

namespace AuxNs1478

theorem comp {F : Type} [Field F] [Algebra F aux_sym_7787] {s r r' : ℕ} {b : Fin s → aux_sym_7787}
    {u : Fin r' → Fin s → aux_sym_7787} {η : ℝ} (h : AuxNs6129 F b u η) (σ : Fin r → Fin r') : AuxNs6129 F b (fun a => u (σ a)) η where
  aux_sym_2144 γ i j e a := h.aux_sym_2144 γ i j e (σ a)
  inf τ a := h.inf τ (σ a)
  fin v aux_sym_6589 p hp hl := by
    obtain ⟨⟨ρ, c, h1, h2, h3⟩, h4, h5, aux_sym_10106⟩ := h.fin v aux_sym_6589 p hp hl
    exact ⟨⟨fun a => ρ (σ a), c, fun a => h1 _, h2, fun a => h3 _⟩, fun a => h4 _, fun a => h5 _, fun a => aux_sym_10106 _⟩

theorem aux_sym_302 (hC : AuxNs9.AuxNs985) (d s : ℕ) (ε : ℝ) (x y : ℕ → ℕ) (aux_sym_4537 : Monotone x)
    (hD : ∀ (n : ℕ) (A : Finset (MvPolynomial (Fin s) ℤ)), (∀ p ∈ A, aux_sym_5460 p ≤ x n) →
      ∃ Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ), (∀ n, 0 ∉ Z n) ∧ (∀ k, ∀ p ∈ Z k, aux_sym_5460 p ≤ y n) ∧
        numberFieldDef_25 fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → aux_sym_7787, AuxNs395 F b →
          ∃ (r : ℕ) (u : Fin r → Fin s → aux_sym_7787), aux_sym_4585 b u A Z ∧ AuxNs6129 F b u (ε * (ht b + 1)))
    (hV : ∀ (k : ℕ) (q : MvPolynomial (Fin k) ℤ), q ≠ 0 → ∃ Y : Finset (MvPolynomial (Fin k) ℤ),
      (∀ n, aux_sym_5460 q ≤ y n → ∀ q' ∈ Y, aux_sym_5460 q' ≤ x (n + 1)) ∧
        ∀ b : Fin k → aux_sym_7787, aeval b q = 0 → ∃ q' ∈ Y, aeval b q' = 0 ∧ aux_sym_5438 b q' ≠ 0) (k : ℕ) : ∀ n, n + k = s →
    ∀ Q : Finset (Fin n → MvPolynomial (Fin s) ℤ), (∀ p ∈ Q, ∀ j, aux_sym_5460 (p j) ≤ x n) →
      ∃ P : Finset (Σ n, Fin n → MvPolynomial (Fin s) ℤ), (∀ p ∈ P, ∀ j, aux_sym_5460 (p.2 j) ≤ x s) ∧
      numberFieldDef_25 fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → aux_sym_7787, AuxNs395 F b → ∀ p ∈ Q, (∀ j, aeval b (p j) = 0) →
        LinearIndependent aux_sym_7787 (fun j => aux_sym_5438 b (p j)) →
        ∃ p ∈ P, ∃ (r : ℕ) (u : Fin r → Fin s → aux_sym_7787), AuxNs4866 p.2 b u ∧ AuxNs6129 F b u (ε * (ht b + 1)) := by
  have im : ∀ n ≤ s, ∀ Q : Finset (Fin n → MvPolynomial (Fin s) ℤ), (∀ p ∈ Q, ∀ j, aux_sym_5460 (p j) ≤ x n) →
      ∀ p ∈ (Q.image fun p => ⟨n, p⟩ : Finset (Σ n, Fin n → MvPolynomial (Fin s) ℤ)), ∀ j, aux_sym_5460 (p.2 j) ≤ x s := by
    intro n hn Q hQ p hp
    obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hp
    exact fun j => (hQ p' hp' j).trans (aux_sym_4537 hn)
  induction k with
  | zero =>
    intro n hn Q hQ
    refine ⟨Q.image fun p => ⟨n, p⟩, im n (by omega) Q hQ, fun F _ _ _ _ b _ p hp h0 hi =>
      ⟨⟨n, p⟩, Finset.mem_image_of_mem _ hp, 0, Fin.elim0,
      ⟨hn, linearIndependent_empty_type, hi, fun j => ⟨h0 j, fun a => a.elim0⟩⟩, fun _ _ _ _ a => a.elim0,
      fun _ a => a.elim0, fun v _ _ _ _ => ⟨⟨Fin.elim0, 0, fun a => a.elim0, fun _ => by simp, fun a => a.elim0⟩,
        fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩⟩⟩
  | succ k ih =>
    intro n hn Q hQ
    obtain ⟨Z, aux_sym_5944, hZc, H⟩ := hD n (Q.biUnion fun p => Finset.univ.image p) fun q hq => by
      obtain ⟨p, hp, hq⟩ := Finset.mem_biUnion.1 hq
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      exact hQ p hp j
    choose! Y h_step_43800 hY using hV (k + 1)
    obtain ⟨P, hPc, hP⟩ := ih (n + 1) (by omega) (Q.biUnion fun p => Finset.univ.biUnion fun T : Fin (k + 1) → Fin s =>
      (Z (k + 1)).biUnion fun q => (Y q).image fun q' => Fin.cons (rename T q') p) fun p' hp' => by
        obtain ⟨p, hp, hp'⟩ := Finset.mem_biUnion.1 hp'
        obtain ⟨T, -, hp'⟩ := Finset.mem_biUnion.1 hp'
        obtain ⟨q, hq, hp'⟩ := Finset.mem_biUnion.1 hp'
        obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hp'
        exact Fin.cases ((MvpolyFinsetNs2.le_of_mvpoly_lem_114 T q').trans (h_step_43800 q (fun h => aux_sym_5944 _ (h ▸ hq)) n (hZc _ q hq) q' hq'))
          fun j => (hQ p hp j).trans (aux_sym_4537 (Nat.le_succ n))
    refine ⟨P ∪ Q.image fun p => ⟨n, p⟩, fun p hp => (Finset.mem_union.1 hp).elim (hPc p) (im n (by omega) Q hQ p),
      fun F _ _ _ hd b hb p hp h0 hi => ?_⟩
    obtain ⟨r', u, ⟨h1, h2⟩, hm⟩ := H F hd b hb
    obtain ⟨r, T, hT, hr, hy⟩ := (hC aux_sym_7787 s).1 n _ hi
    obtain rfl : r = k + 1 := by omega
    rcases h2 (k + 1) (by omega) T with ⟨q, hq, aux_sym_2439⟩ | h3
    · obtain ⟨q', hq', h4, h5⟩ := hY q (fun h => aux_sym_5944 _ (h ▸ hq)) _ aux_sym_2439
      have aux_sym_10106 := hy (aux_sym_5438 b (rename T q')) (fun h => h5 (funext fun i => by
        have := congrFun h (T i)
        rwa [aux_sym_5438, pderiv_rename hT, aeval_rename] at this)) fun i hi => by
          rw [aux_sym_5438, pderiv_eq_zero_of_notMem_vars fun h => ?_, map_zero]
          obtain ⟨j, _, rfl⟩ := mem_vars_rename T q' h
          exact hi ⟨j, rfl⟩
      obtain ⟨p', hp', h7⟩ := hP F hd b hb (Fin.cons (rename T q') p) (Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_biUnion.2
        ⟨T, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨q, hq, Finset.mem_image_of_mem _ hq'⟩⟩⟩)
        (Fin.cases (by rw [Fin.cons_zero, aeval_rename]; exact h4) fun j => h0 j)
        (by convert aux_sym_10106 using 2 with j; exact Fin.cases rfl (fun _ => rfl) j)
      exact ⟨p', Finset.mem_union_left _ hp', h7⟩
    · obtain ⟨σ, hσ⟩ := (hC aux_sym_7787 s).2 _ _ u T h3
      exact ⟨⟨n, p⟩, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp), k + 1, fun a => u (σ a),
        ⟨hr, hσ, hi, fun j => ⟨h0 j, fun a => h1 _ _ (Finset.mem_biUnion.2
          ⟨p, hp, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩) (h0 j)⟩⟩, comp hm σ⟩

end AuxNs1478

theorem aux_sym_1939 : AuxNs1478 := by
  rintro ⟨aux_sym_10316, ⟨aux_sym_10117, aux_sym_825, -, aux_sym_7133⟩, hD⟩ ⟨aux_sym_3048, ⟨h_step_31345, aux_sym_9048, aux_sym_6617, h_step_12565⟩, hV⟩ hC
  have aux_sym_8498 : AuxNs5212 aux_sym_10117 := .of_computable_lem_20 aux_sym_825
  have tV : AuxNs5212 h_step_31345 := .of_computable_lem_20 aux_sym_9048
  obtain ⟨H, aux_sym_826, -, hH⟩ := AuxNs5212.iterate (G := fun c => c + h_step_31345 (aux_sym_10117 c)) (by fun_prop)
  refine ⟨fun p => H (sz p), aux_sym_826.comp AuxNs5212.id'.size, fun d s ε hε => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = sz (d, s, aux_decl_401 ε) := ⟨_, rfl⟩
  have hm' : m = d + (s + sz (aux_decl_401 ε)) := hm
  let x : ℕ → ℕ := fun n => Nat.rec 0 (fun _ t => t + m + h_step_31345 (aux_sym_10117 (t + m))) n
  have xs : ∀ n, x (n + 1) = x n + m + h_step_31345 (aux_sym_10117 (x n + m)) := fun _ => rfl
  obtain ⟨P, hPc, hP⟩ := AuxNs1478.aux_sym_302 hC d s ε x (fun n => aux_sym_10117 (x n + m))
    (monotone_nat_of_le_succ fun n => by rw [xs]; omega)
    (fun n A hA => by
      obtain ⟨Z, h1, h2, h3⟩ := hD d s A ε hε (x n) hA
      refine ⟨Z, h1, fun k p hp => (h2 k p hp).trans ((aux_sym_7133 _).trans_eq (congrArg aux_sym_10117 ?_)), h3⟩
      show d + (s + (x n + sz (aux_decl_401 ε))) = _
      omega)
    (fun k q hq => by
      obtain ⟨Y, h1, h2⟩ := hV k q hq
      exact ⟨Y, fun n hn q' hq' => (h1 q' hq').trans ((h_step_12565 _).trans ((aux_sym_6617 hn).trans (Nat.le_add_left _ _))), h2⟩)
    s 0 (zero_add s) {Fin.elim0} fun _ _ j => j.elim0
  refine ⟨P, fun p hp j => (hPc p hp j).trans ?_, fun F _ _ _ hd b hb =>
    hP F hd b hb _ (Finset.mem_singleton_self _) (fun j => j.elim0) linearIndependent_empty_type⟩
  beta_reduce
  rw [← hm]
  exact hH x s m (by omega) (Nat.zero_le _) fun i _ => ⟨x i + m, le_rfl, (xs i).le⟩

end aux_sym_5167.aux_sym_7037
