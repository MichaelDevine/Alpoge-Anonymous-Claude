import Proofs.MvPolynomial.MvpolySubmoduleComplexLe
import Proofs.Matrix.MatrixDetSubmodule45
import Proofs.Galois.GaloisIntermediateFieldValuationEqZero

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_7103.AuxNs1202
open Matrix MvPolynomial aux_sym_6671 aux_sym_4729.AuxNs924 Filter
open aux_sym_6671.aux_sym_298.MatrixDetNs28 (aux_sym_7739)
open aux_sym_6671.H.AuxNs2578 (aux_sym_4014 aux_lem_28347)
variable {R : ℕ}

theorem of_complex_lem_387 {ι : Type} [Fintype ι] {J : Matrix ι ι ℂ} {u : ι → ℂ} {μ : ℂ} (l : Fintype.card ι ≤ R) (h : ∀ i j, aux_sym_1701 R (J i j))
    (e : J *ᵥ u = μ • u) (z : u ≠ 0) : aux_sym_1701 (aux_sym_9569^[5] R) μ := by
  classical
  obtain ⟨i₀, z⟩ := Function.ne_iff.1 z
  have l' := (l.trans (aux_le_lem_10351 R)).trans (aux_le_lem_10351 _)
  let w : (ι × ι → Fin (aux_sym_9569 R + 1)) × ι → ℂ := fun a => u a.2 / u i₀ * aux_sym_10603 (aux_sym_9569 R) (fun p : ι × ι => J p.1 p.2) a.1
  refine AuxNs231.aux_sym_10448 (B := aux_sym_9569 (aux_sym_9569 (aux_sym_9569 R))) (v := w) (i₀ := (0, i₀)) (fun ⟨a, i⟩ => ?_) (by simp only [w, aux_eq_lem_10955, div_self z, mul_one])
    (aux_sym_9569 R).factorial_pos ((aux_lem_14268 _).trans (aux_le_lem_10351 _)) ((Fintype.card_prod _ _).trans_le
      (aux_sym_351 (card_le_lem_15 ((Fintype.card_prod _ _).trans_le (aux_sym_351 l l))) l'))
  convert (AuxNs924.L.aux_sym_39 fun j (_ : j ∈ Finset.univ) => (aux_sym_9001 (c := fun p : ι × ι => J p.1 p.2) (k := (i, j)) (aux_sym_8505 (h i j) (aux_le_lem_10351 R)) a).aux_sym_387
    (z := u j / u i₀) fun b => AuxNs924.L.aux_sym_363 (v := w) (b, j)).mono (B' := aux_sym_9569 (aux_sym_9569 (aux_sym_9569 R))) (by simpa using aux_sym_351 l' le_rfl) using 1
  have : μ * u i = ∑ j, J i j * u j := (congrFun e i).symm
  simp only [w]
  rw [mul_assoc, ← mul_assoc μ, ← mul_div_assoc, this, Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring
theorem complex_eq_of_matrix_card_lem {ι : Type} [Fintype ι] {J : Matrix ι ι ℂ} {μ : ℂ} (b : aux_sym_6058 R) (l : Fintype.card ι ≤ R) (h : ∀ i j, aux_sym_1701 R (J i j))
    (m : aux_sym_1701 R μ) : aux_sym_7604 (A 1 R) fun u : ι → ℂ => J *ᵥ u = μ • u := fun _ u _ u' q k => funext fun i => by
  have r : 2 ≤ R := le_trans (by omega) (show 65536 ≤ R from b)
  have p : ∀ c j, aux_sym_1701 R c → AuxNs30 (aux_sym_9569^[8] R) (C c * X (j, ()) : MvPolynomial (ι × Unit) ℂ) := fun c j a =>
    aux_lem_8308 (by simpa using l) (mvpoly_lem_295 a) (aux_sym_10128 (by omega) _) r
  have e : ∀ u : ι → ℂ, (J *ᵥ u) i = (μ • u) i ↔ eval (fun j : ι × Unit => u j.1) (∑ j, C (J i j) * X (j, ())) =
      eval (fun j : ι × Unit => u j.1) (C μ * X (i, ())) := fun u => by simp [mulVec, dotProduct]
  exact (e u').2 ((q _ _ (aux_sym_2248 (sum_of_card_lem_2 (R := aux_sym_9569^[8] R) (l.trans (aux_sym_2349 _ _)) fun j _ => p _ j (h i j)) (aux_le_lem_5047 (k := 12) b))
    (aux_sym_2248 (p μ i m) (aux_le_lem_5047 b))).1 ((e u).1 (congrFun k i)))
theorem aux_eq_lem_15620 {N : ℕ} (T : aux_sym_5046 N ℂ) (s : ℂ) (v : Fin N → ℂ) : aux_sym_7739 1 0 T *ᵥ Fin.cons s v = Fin.cons s (T *ᵥ v) := by
  funext i
  cases i using Fin.cases <;> simp [aux_sym_7739, mulVec, dotProduct, Fin.sum_univ_succ]
theorem aux_sym_7358 (aux_sym_4538 : K.submoduleComplexCardDef) (R N : ℕ) (J W : aux_sym_5046 (N + 1) ℂ) (T : aux_sym_5046 N ℂ) (b : aux_sym_6058 R) (n : N < R) (aux_sym_5952 : ∀ i j, aux_sym_1701 R (J i j))
    (h0 : ∀ i, aux_sym_1701 R (W i 0)) (hW : W.det ≠ 0) (e : J * W = W * aux_sym_7739 1 0 T) (top : ⨆ μ, Module.End.eigenspace T.mulVecLin μ = ⊤)
    (h1 : (T - 1).det ≠ 0) : ∃ (P : aux_sym_5046 N ℂ) (Λ : Fin N → ℂ), P.det ≠ 0 ∧ T * P = P * diagonal Λ ∧ (∀ a, aux_sym_1701 (A 30 R) (Λ a)) ∧
      ∀ i j, aux_sym_1701 (A 30 R) ((W * aux_sym_7739 1 0 P) i j) := by
  have aux_sym_9412 := mulVec_injective_of_det_ne_zero hW
  have n : Fintype.card (Fin (N + 1)) ≤ R := (Fintype.card_fin _).trans_le n
  have sp : ⊤ ≤ Submodule.span ℂ (Set.range (Subtype.val :
      {v : Fin N → ℂ // ∃ μ : ℂ, aux_sym_1701 (A 30 R) μ ∧ T *ᵥ v = μ • v ∧ ∀ i, aux_sym_1701 (A 30 R) ((W *ᵥ Fin.cons 0 v) i)} → _)) := by
    refine top.ge.trans (iSup_le fun μ v aux_sym_6589 => ?_)
    replace aux_sym_6589 : T *ᵥ v = μ • v := Module.End.mem_eigenspace_iff.1 aux_sym_6589
    by_cases z : v = 0
    · exact z ▸ zero_mem _
    have m1 : μ ≠ 1 := fun c => z (eq_zero_of_mulVec_eq_zero h1 (by rw [sub_mulVec, aux_sym_6589, c, one_smul, one_mulVec, sub_self]))
    have k : J *ᵥ W *ᵥ Fin.cons 0 v = μ • W *ᵥ Fin.cons 0 v := by
      rw [mulVec_mulVec, e, ← mulVec_mulVec, aux_eq_lem_15620, aux_sym_6589, ← mulVec_smul]
      exact congrArg _ (funext (Fin.cases (mul_zero μ).symm fun _ => rfl))
    have al : aux_sym_1701 (A 1 R) μ := aux_sym_8505 (of_complex_lem_387 n aux_sym_5952 k fun c => z (funext fun i => congrFun (eq_zero_of_mulVec_eq_zero hW c) i.succ)) (aux_le_lem_5047 b)
    let π := LinearMap.funLeft ℂ ℂ (Fin.succ (n := N)) ∘ₗ W⁻¹.mulVecLin
    have hπ : ∀ s x, π (W *ᵥ Fin.cons s x) = x := fun s x => by
      show (W⁻¹ *ᵥ W *ᵥ Fin.cons s x) ∘ Fin.succ = x
      rw [mulVec_mulVec, nonsing_inv_mul _ hW.isUnit, one_mulVec]; rfl
    rw [← hπ 0 v]
    have r := aux_le_lem_2368 1 R
    have r' := r.trans (aux_le_lem_2368 1 _)
    refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ ((aux_sym_4538 _ _ (Module.End.eigenspace J.mulVecLin μ) (le_trans b r')
      (n.trans r') fun w a w' a' q h => Module.End.mem_eigenspace_iff.2 (complex_eq_of_matrix_card_lem (le_trans b r) (n.trans r) (fun i j => aux_sym_8505 (aux_sym_5952 i j) r) al
        w a w' a' q (Module.End.mem_eigenspace_iff.1 h))).le (Module.End.mem_eigenspace_iff.2 k)))
    rintro u ⟨k', a⟩
    replace k' : J *ᵥ u = μ • u := Module.End.mem_eigenspace_iff.1 k'
    obtain ⟨x, hx⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det W).2 hW.isUnit) u
    rw [← Fin.cons_self_tail x] at hx
    rw [← hx, mulVec_mulVec, e, ← mulVec_mulVec, aux_eq_lem_15620, ← mulVec_smul] at k'
    rw [show x 0 = 0 from by_contra fun c => m1 (mul_left_eq_self₀.1 (congrFun (aux_sym_9412 k') 0).symm |>.resolve_right c)] at hx
    refine Submodule.subset_span ⟨⟨Fin.tail x, μ, aux_sym_8505 al (aux_lem_29977 (by omega) R), funext fun i => congrFun (aux_sym_9412 k') i.succ, fun i => ?_⟩,
      (hπ 0 _).symm.trans (congrArg π hx)⟩
    rw [hx]
    rw [aux_eq_lem_6854, aux_eq_lem_6854] at a
    exact aux_sym_8505 (a (i, ())) (aux_lem_29977 (by omega) R)
  obtain ⟨κ, a, -, s, li⟩ := exists_linearIndependent' ℂ (Subtype.val :
    {v : Fin N → ℂ // ∃ μ : ℂ, aux_sym_1701 (A 30 R) μ ∧ T *ᵥ v = μ • v ∧ ∀ i, aux_sym_1701 (A 30 R) ((W *ᵥ Fin.cons 0 v) i)} → _)
  have ε := ((Module.Basis.mk li (sp.trans s.ge)).indexEquiv (Pi.basisFun ℂ (Fin N))).symm
  choose Λ l1 aux_sym_1247 aux_sym_2187 using fun k => (a (ε k)).2
  refine ⟨of fun i k => (a (ε k)).1 i, Λ, ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1
    (li.comp ε ε.injective))).ne_zero, Matrix.ext fun i k => ?_, l1, fun i j => ?_⟩
  · rw [mul_diagonal, mul_comm _ (Λ k)]
    exact congrFun (aux_sym_1247 k) i
  · cases j using Fin.cases with
    | zero => simpa [mul_apply, Fin.sum_univ_succ, aux_sym_7739] using aux_sym_8505 (h0 i) (aux_le_lem_2368 30 R)
    | succ k => simpa [mul_apply, Fin.sum_univ_succ, aux_sym_7739, mulVec, dotProduct] using aux_sym_2187 k i

section
variable {V : ValuationSubring ℂ} {p N : ℕ}
theorem aux_sym_6534 (c : ℤ) : V.valuation c ≤ 1 := (V.valuation_le_one_iff _).2 (intCast_mem V c)
theorem aux_sym_7789 (c : ℕ) : V.valuation c ≤ 1 := (V.valuation_le_one_iff _).2 (natCast_mem V c)
theorem aux_sym_10892 (h : p ∣ N) (e : V.valuation N = 1) : V.valuation p = 1 := by
  obtain ⟨q, rfl⟩ := h
  rw [Nat.cast_mul, map_mul] at e
  exact (aux_sym_7789 p).antisymm (e.ge.trans (mul_le_of_le_one_right' (aux_sym_7789 q)))
theorem aux_sym_5049 (h : p.Coprime N) (l : V.valuation p < 1) : V.valuation N = 1 := (aux_sym_7789 N).eq_of_not_lt fun k => by
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 h
  have e : (a * p + b * N : ℂ) = 1 := by exact_mod_cast e
  have := V.valuation.map_add_lt (x := a * p) (y := b * N) ((map_mul _ _ _).trans_lt ((mul_le_of_le_one_left' (aux_sym_6534 a)).trans_lt l))
    ((map_mul _ _ _).trans_lt ((mul_le_of_le_one_left' (aux_sym_6534 b)).trans_lt k))
  simp [e] at this
theorem aux_lem_102 (h : ∀ p : ℕ, p.Prime → V.valuation p = 1) (z : 0 < N) : V.valuation N = 1 := by
  induction N using induction_on_primes with
  | zero => omega
  | one => simp
  | prime_mul p a k ih => rw [Nat.cast_mul, map_mul, h p k, ih (Nat.pos_of_mul_pos_left z), mul_one]
theorem aux_sym_10462 (h : p.Prime) : ∃ V : ValuationSubring ℂ, V.valuation p < 1 := by
  obtain ⟨V, -, k⟩ := (Ideal.span {(p : (⊥ : Subring ℂ))}).image_subset_nonunits_valuationSubring (Ideal.span_singleton_ne_top fun u => by
    obtain ⟨⟨_, m⟩, e⟩ := u.exists_right_inv
    obtain ⟨n, rfl⟩ := Subring.mem_bot.1 m
    have e : (p * n : ℂ) = 1 := congrArg Subtype.val e
    exact h.not_dvd_one (Int.natCast_dvd_natCast.1 (Dvd.intro n (by exact_mod_cast e))))
  exact ⟨V, V.mem_nonunits_iff.1 (k ⟨_, Ideal.mem_span_singleton_self _, rfl⟩)⟩
end
def aux_decl_311 {Ω : Type} (O : Ω → ValuationSubring ℂ) : Filter Ω :=
  ⟨{s | ∃ N : ℕ, 0 < N ∧ ∀ ω, (O ω).valuation N = 1 → ω ∈ s}, ⟨1, one_pos, fun _ _ => trivial⟩,
    fun ⟨N, p, k⟩ l => ⟨N, p, fun ω e => l (k ω e)⟩, fun ⟨N, p, k⟩ ⟨N', p', k'⟩ => ⟨N * N', Nat.mul_pos p p', fun ω e =>
      ⟨k ω (aux_sym_10892 (dvd_mul_right N N') e), k' ω (aux_sym_10892 (dvd_mul_left N' N) e)⟩⟩⟩
variable {σ : Type} [Fintype σ] {𝓕 : Set ((σ → ℂ) → ℂ)} {f g : (σ → ℂ) → ℂ}
theorem aux_sym_4565 (h : aux_sym_7951 ℂ R f) : ∃ P : MvPolynomial σ aux_sym_4014, ∀ x, f x = aeval x P := by
  obtain ⟨P, p, e⟩ := h ()
  obtain ⟨P, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap aux_sym_4014 ℂ) (x := P)).2 fun c k => by
    obtain ⟨μ, -, rfl⟩ := mem_coeffs_iff.1 k
    obtain ⟨Q, q, -, -, z⟩ := p.2 μ
    exact ⟨⟨_, mem_algebraicClosure_iff.2 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ⟨Q, q, z⟩)⟩, rfl⟩
  exact ⟨rename (Prod.fst : σ × Unit → σ) P, fun x => ((e x).trans (eval_map _ _ _)).trans (aeval_rename _ x P).symm⟩
theorem aux_lem_401 (hP : ∀ f ∈ insert g 𝓕, aux_sym_7951 ℂ R f) (h : ∀ x, (∀ i, IsAlgebraic ℚ (x i)) → (∀ f ∈ 𝓕, f x = 0) → g x = 0) :
    ∃ N : ℕ, 0 < N ∧ ∀ V : ValuationSubring ℂ, V.valuation N = 1 →
      ∀ x, (∀ i, x i ∈ V) → (∀ f ∈ 𝓕, V.valuation (f x) < 1) → V.valuation (g x) < 1 := by
  obtain ⟨G, hG⟩ := aux_sym_4565 (hP g (.inl rfl))
  obtain ⟨N, aux_sym_3759, k⟩ := aux_lem_28347 (Ω := {ω : ValuationSubring ℂ × (σ → ℂ) // (∀ i, ω.2 i ∈ ω.1) ∧ ∀ f ∈ 𝓕, ω.1.valuation (f ω.2) < 1})
    (aux_decl_311 (·.1.1)) (·.1.1) (·.1.2) (fun N p => ⟨N, p, fun _ e => e⟩) (·.2.1) G fun x k => by
      rw [← map_eq_zero (algebraMap aux_sym_4014 ℂ), ← aeval_algebraMap_apply, ← hG]
      refine h _ (fun i => mem_algebraicClosure_iff.1 (x i).2) fun f m => ?_
      obtain ⟨P, e⟩ := aux_sym_4565 (hP f (.inr m))
      rw [e, aeval_algebraMap_apply, k P (.of_forall fun ω => e _ ▸ ω.2.2 f m), map_zero]
  exact ⟨N, aux_sym_3759, fun V e x a c => (congrArg V.valuation (hG x)).trans_lt (k ⟨(V, x), a, c⟩ e)⟩
theorem aux_sym_3308 (aux_sym_3597 : K.auxDef_8317) (b : aux_sym_6058 R) (n : Fintype.card σ ≤ R) (hP : ∀ f ∈ insert g 𝓕, aux_sym_7951 ℂ R f) : aux_sym_5796 (A 1 R) fun V (_ : Unit) =>
    ∀ x, (∀ i, x i ∈ V) → (∀ f ∈ 𝓕, V.valuation (f x) < 1) → V.valuation (g x) < 1 := fun V _ V' _ q s x' a c => by
  have r : 1 ≤ R := le_trans (by omega) (show 65536 ≤ R from b)
  have one : AuxNs30 R (C 1 : MvPolynomial (AuxNs165.ι ℂ (σ → ℂ)) ℂ) := mvpoly_lem_295 (by simpa using aux_lem_17504 (K := ℂ) (c := 1) (by simpa using r) r)
  have e1 : ∀ x : σ → ℂ, ev (K := ℂ) x (C 1) = 1 := fun x => eval_C 1
  obtain ⟨x, q⟩ := aux_sym_3597 Unit (σ → ℂ) R b ((Fintype.card_eq_zero_iff.2 (inferInstanceAs (IsEmpty Empty))).trans_le (Nat.zero_le R))
    ((Fintype.card_congr (Equiv.prodPUnit σ)).trans_le n) V' () V () (fun P Q p p' => (q P Q p p').symm) x'
  replace q : ∀ P Q, AuxNs30 R P → AuxNs30 R Q → (V'.1.valuation (ev x' P) ≤ V'.1.valuation (ev x' Q) ↔
    V.1.valuation (ev x P) ≤ V.1.valuation (ev x Q)) := aux_lem_27983 q
  have t : ∀ f ∈ insert g 𝓕, V'.1.valuation (f x') < 1 ↔ V.1.valuation (f x) < 1 := fun f m => by
    obtain ⟨P, p, e⟩ := hP f m ()
    replace e : ∀ x, ev x P = f x := fun x => (e x).symm
    simpa only [e, e1, Valuation.map_one, not_le] using (q _ _ one p).not
  refine (t g (.inl rfl)).2 (s x (fun i => ?_) fun f m => (t f (.inr m)).1 (c f m))
  obtain ⟨P, p, e⟩ : ∃ P, AuxNs30 R P ∧ ∀ x : σ → ℂ, ev (K := ℂ) x P = x i :=
    ⟨X (i, ()), aux_sym_10128 r _, fun x => eval_X (f := AuxNs165.e (K := ℂ) x) (i, ())⟩
  have := q _ _ p one
  simp only [e, e1, Valuation.map_one, ValuationSubring.valuation_le_one_iff] at this
  exact this.1 (a i)
theorem lt_of_complex_card_lem (aux_sym_3597 : K.auxDef_8317) (v1 : K.aux_sym_9435) (b : aux_sym_6058 R) (n : Fintype.card σ ≤ R) (hP : ∀ f ∈ insert g 𝓕, aux_sym_7951 ℂ R f)
    (h : ∀ x, (∀ i, IsAlgebraic ℚ (x i)) → (∀ f ∈ 𝓕, f x = 0) → g x = 0) (O : ValuationSubring ℂ)
    (o : O.valuation ((A 9 R).factorial : ℂ) = 1) :
    ∀ x, (∀ i, x i ∈ O) → (∀ f ∈ 𝓕, O.valuation (f x) < 1) → O.valuation (g x) < 1 := by
  obtain ⟨N, aux_sym_3759, hN⟩ := aux_lem_401 hP h
  have aux_sym_1303 := v1 _ _ (le_trans b (aux_le_lem_2368 1 R)) (aux_sym_3308 aux_sym_3597 b n hP) fun c => by
    obtain ⟨p, l, k⟩ := Nat.exists_infinite_primes (c + N + 1)
    obtain ⟨V, v⟩ := aux_sym_10462 k
    exact ⟨p, k, by omega, V, v, hN V (aux_sym_5049 (k.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt aux_sym_3759 (by omega))) v)⟩
  have l := aux_lem_29977 (show 1 ≤ 9 by omega) R
  generalize A 1 R = a at aux_sym_1303 l
  generalize A 9 R = a' at o l
  by_cases c : ∀ p : ℕ, p.Prime → O.valuation p = 1
  · exact hN O (aux_lem_102 c aux_sym_3759)
  obtain ⟨p, c⟩ := not_forall.1 c
  obtain ⟨k, c⟩ := Classical.not_imp.1 c
  exact aux_sym_1303 p k (not_le.1 fun u => c (aux_sym_10892 (Nat.dvd_factorial k.pos (u.trans l)) o)) O ((aux_sym_7789 p).lt_of_ne c)

end aux_sym_4729.aux_sym_7103.AuxNs1202
