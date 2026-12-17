import Proofs.Matrix.MatrixSubmoduleLinearMap95
import Proofs.Valuation.ValuationIdealLocalRingLt

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_3000.Q
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.aux_sym_4702.aux_sym_6157.aux_sym_6412 aux_sym_6671.AuxNs64
open aux_sym_6671.aux_sym_3000.P hiding aux_sym_326
open aux_sym_6671.aux_sym_2902.AuxStruct26 (aux_eq_lem_7136 aux_lem_3805)
open aux_sym_6671.aux_sym_2902 (aux_sym_9930 aux_sym_3395 eq_of_ring_hom_lem_405 aux_sym_6933 aux_lem_4726 aux_lem_30736 aux_sym_6724 aux_sym_9260 auxDef_13783 aux_lem_419 aux_sym_10111)
open aux_sym_6671.AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv aux_sym_10349 AuxNs104 aux_sym_6058 aux_decl_38 aux_sym_79 aux_sym_326 auxDef_501 auxDef_8790 aux_sym_5458)
variable {D : AuxStruct54} {p d M N j e : ℕ} {v : aux_sym_360 p} {V : ValuationSubring ℂ} {C : D.AuxNs171} {T : aux_sym_6157} {o : AuxNs895 T D} {m : T.aux_sym_6412} {g g' : T.G}
  {γ γ' : aux_sym_5527 D.n} {A : Subgroup T.G} {x x' : T.X} {σ : ℂ ≃+* ℂ} {u : ℕ → aux_sym_5046 D.n ℤ} {E : aux_sym_5046 D.n ℂ} {c y y' : aux_sym_3583 D.n ℝ} {𝔱 : aux_sym_5898 D.n}

theorem aux_lem_9395 (h : o.mat g = aux_sym_3395 γ.1) (k : o.mat g' = aux_sym_3395 γ'.1) : o.mat (g * g') = aux_sym_3395 (γ * γ').1 := by rw [map_mul, h, k, ← aux_eq_lem_7136]; rfl
theorem aux_eq_lem_11627 (h : o.mat g = aux_sym_3395 γ.1) : o.mat g⁻¹ = aux_sym_3395 γ⁻¹.1 :=
  left_inv_eq_right_inv (a := aux_sym_3395 γ.1) (by rw [← h, ← map_mul, inv_mul_cancel, map_one]) (aux_eq_lem_10532 (R := ℚ) γ).1
theorem aux_eq_lem_12880 (h : o.mat g = aux_sym_3395 γ.1) (n : ℕ) : o.mat (g ^ n) = aux_sym_3395 (γ ^ n).1 := by
  induction n with
  | zero => rw [pow_zero, pow_zero, map_one]; exact aux_sym_1308.symm
  | succ n i => rw [pow_succ, pow_succ]; exact aux_lem_9395 i h
theorem aux_eq_lem_619 (h : o.mat g = aux_sym_3395 γ.1) (x : T.X) : o.pr (g • x) = aux_sym_47 γ (o.pr x) := by rw [o.eqv, h, aux_eq_lem_2869]
theorem eq_of_complex_lem_887 (t : ℂˣ) (x : T.X) : o.pr (t • x) = o.pr x := ((o.im.2 _ _).2 ⟨t, rfl⟩).symm
theorem aux_sym_3720 (x : T.X) : o.pr x ∈ D.X := o.im.1.le ⟨x, rfl⟩
theorem aux_iff_lem_387 (is : Is o 1 C M m) : g ∈ m.Γ ↔ ∃ γ ∈ D.aux_sym_5807 M, o.mat g = aux_sym_3395 γ.1 := by simpa using is.aux_sym_5807 g
theorem aux_eq_lem_1537 (is : Is o 1 C M m) (h : γ ∈ D.aux_sym_5807 M) : ∃ g ∈ m.Γ, o.mat g = aux_sym_3395 γ.1 :=
  let ⟨g, e⟩ := (o.inj.2 _).2 (aux_exists_lem_302 h); ⟨g, (aux_iff_lem_387 is).2 ⟨γ, h, e⟩, e⟩
theorem aux_lem_5485 (D : AuxStruct54) : aux_sym_10430 D D 1 1 := by
  have h : D.Hom D 1 := ⟨by simp, fun y hy => by simpa using hy⟩
  exact ⟨one_pos, h, 1, h, one_mul _, one_mul _, fun i j => by simp only [one_apply]; split_ifs <;> simp⟩
theorem aux_sym_8097 (aux_sym_9439 : auxDef_13342) (C : D.AuxNs171) : ∃ (T : aux_sym_6157) (o : AuxNs895 T D) (m : T.aux_sym_6412), Is o 1 C 3 m :=
  let ⟨T, o, h⟩ := aux_sym_9439 D 1 (fun _ => D) (fun _ => C) (fun _ => 1) (fun _ => 3) one_pos fun _ => ⟨⟨1, aux_lem_5485 D⟩, three_pos, dvd_rfl⟩
  ⟨T, o, h 0⟩
theorem aux_sym_1362 {t : ℂˣ} (h : ∀ i, T.ev (t • x) (m.z i) = T.ev x (m.z i)) : t = 1 := by
  obtain ⟨c, k, n⟩ := ((m.aux_sym_8060 _).1 ⟨x, rfl⟩).1
  obtain ⟨i, r⟩ := Finsupp.support_nonempty_iff.2 (show c ≠ 0 by rintro rfl; exact m.aux_sym_9719.1.ne (by simpa using m.aux_sym_9719.2 _ k))
  exact Units.ext ((mul_eq_right₀ (n i r)).1 (by simpa using (m.aux_sym_7014 i t x).symm.trans (h i)))
theorem coprime_of_prime_lem {n : ℕ} (hp : p.Prime) (h : N ∈ auxDef_501 n p) : N.Coprime p :=
  ((Nat.Prime.coprime_iff_not_dvd hp).2 fun k => h.2 p hp k (Dvd.intro _ rfl)).symm
theorem lt_of_prime_coprime_lem (hp : p.Prime) (h : N.Coprime p) : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; exact hp.one_lt.ne' (by simpa using h))
theorem aux_lem_26791 (inj : auxDef_3965) (G : AuxStruct77 m V p) {I τ} (c : auxDef_1495 m V x I τ) (r : m.AuxNs243 aux_sym_4014 x) : aux_sym_10325 m V (p ^ 0) 1 1 AlgEquiv.refl x I τ :=
  ⟨⟨c, r⟩, ⟨fun _ _ => by simp, by simp⟩, fun i => ⟨aux_lem_9251 inj G c (m.aux_mem_lem_1810 V i), fun j a => by simp [mul_comm]⟩⟩
def ringHomComplexDef_15 (C : D.AuxNs171) (o : AuxNs895 T D) (m : T.aux_sym_6412) (x : T.X) (σ : ℂ ≃+* ℂ) : Prop := (∀ i, σ (T.ev x (m.z i)) = T.ev x (m.z i)) ∧
  ∀ y y' u, C.AuxNs1714 σ y y' u → ∃ Ψ, AuxStruct247 C o m 3 σ u Ψ
theorem aux_sym_3421 (is : Is o 1 C 3 m) (r : m.AuxNs243 aux_sym_4014 x) : ∃ K : aux_sym_6424, FiniteDimensional ℚ K ∧ m.AuxNs243 K x ∧ ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) →
    ∀ x', m.AuxNs243 K x' → ringHomComplexDef_15 C o m x' σ := by
  obtain ⟨ζ, a, h⟩ := is.aux_sym_1274
  refine ⟨.adjoin ℚ (Set.range fun i : Option m.κ => i.elim ζ fun i => T.ev x (m.z i)), IntermediateField.finiteDimensional_adjoin
    (Set.forall_mem_range.2 (Option.forall.2 ⟨a.isIntegral, fun i => (mem_algebraicClosure_iff.1 (r i)).isIntegral⟩)),
    fun i => IntermediateField.subset_adjoin _ _ ⟨some i, rfl⟩, fun σ f x' k => ⟨fun i => f _ (k i), fun y y' u n => ?_⟩⟩
  simpa only [AuxStruct247, aux_lem_7875, Matrix.one_mul, Matrix.mul_one] using
    h σ y y' u (f _ (IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩)) n (C.wf _ _ _ _ n).2.2.1
def aux_sym_7954 (C : D.AuxNs171) (o : AuxNs895 T D) (m : T.aux_sym_6412) (v : aux_sym_360 p) : Prop := ∀ σ y y' u Ψ (N : ℕ) j A, C.AuxNs1714 σ y y' u → aux_sym_2711 3 (u 3) 1 →
  AuxStruct247 C o m 3 σ u Ψ → N.Coprime p → auxDef_11428 v o (3 * N) j A → (∀ f, Ψ f ∈ T.aux_sym_35 A ↔ f ∈ T.aux_sym_35 A) ∧ ∀ d ∈ m.Γ, ∀ d' ∈ m.Γ,
    (∀ f ∈ T.aux_sym_35 A, Ψ (T.ρ d f) = T.ρ d' (Ψ f)) → aux_sym_9214 v N j (aux_sym_3395 (u (N * p ^ j)) * o.mat d) (o.mat d' * aux_sym_3395 (u (N * p ^ j)))
section
variable (P : aux_sym_1158 D E) (i : aux_sym_10993 v E)
include P i
theorem aux_eq_lem_15743 (l : auxDef_11428 v o N j A) (g : T.G) : ∀ γ ∈ D.aux_sym_5807 (N * p ^ j), o.mat g = aux_sym_3395 γ.1 → g ∈ A := fun γ h e =>
  (l g).2 ⟨γ, ⟨aux_sym_10111 (Dvd.intro _ rfl) h, aux_sym_1308 (n := D.n) ▸ (aux_lem_16427 P i (aux_sym_8451 h)).2⟩, e⟩
theorem iff_of_prime_lem_12 (hp : p.Prime) (aux_sym_3759 : 0 < N) (k : aux_sym_2902.AuxNs6696 u) {α} :
    aux_sym_9214 v N j α (aux_sym_3395 (u (N * p ^ j))) ↔ Eqv p N α (aux_sym_3395 (u N)) ∧ aux_sym_10349 v D j α (aux_sym_3395 (u (p ^ j))) := by
  have z := Nat.mul_pos aux_sym_3759 (pow_pos hp.pos j)
  have a := aux_lem_14416 (l := p) (k N _ z (Dvd.intro _ rfl))
  have b := (aux_sym_5671 (v := v) (k (p ^ j) _ z (Dvd.intro_left _ rfl))).r i.1
  rw [aux_sym_9214, aux_sym_8342 P i, aux_sym_8342 P i]
  exact and_congr ⟨fun h => aux_lem_4045 h (aux_lem_5075 a), fun h => aux_lem_4045 h a⟩
    ⟨fun h => (h.add b.aux_sym_191).aux_decl_157 (by noncomm_ring), fun h => (h.add b).aux_decl_157 (by noncomm_ring)⟩
theorem of_prime_coprime_lem_3 (hp : p.Prime) (mk : aux_sym_7954 C o m v) (f : ringHomComplexDef_15 C o m x σ) (n : C.AuxNs1714 σ (o.pr x) (o.pr x) u) (k : N.Coprime p)
    (l : auxDef_11428 v o (3 * N) j A) (le : A ≤ m.Γ) {Ψ} (a : AuxStruct247 C o m 3 σ u Ψ) : aux_sym_8053 m σ Ψ A x := by
  obtain ⟨s, h⟩ := a.2.2 _ A (Nat.mul_pos (Nat.mul_pos three_pos (lt_of_prime_coprime_lem hp k)) (pow_pos hp.pos j)) (aux_eq_lem_15743 P i l) x x u n aux_sym_6933
  obtain rfl := aux_sym_1362 (t := s) fun i => by rw [← f.1, ← h _ (aux_mem_lem_466 le (m.aux_sym_961 i)), a.2.1]
  exact ⟨a.1, a.2.1, (mk σ _ _ u Ψ N j A n (C.wf _ _ _ _ n).2.2.1 a k l).1, by rwa [one_smul] at h⟩
theorem aux_lem_8405 (aux_sym_5006 : auxDef_1261) (is : Is o 1 C 3 m) (G : AuxStruct77 m v.V p) (cp : m.auxDef_5809 v.V) (mk : aux_sym_7954 C o m v) {s Φ I τ}
    (B : aux_sym_10325 m v.V (p ^ e) s g Φ x I τ) (F : aux_sym_3981 v.V (p ^ e) σ) (f : ringHomComplexDef_15 C o m x σ) (n : C.AuxNs1714 σ (o.pr x) (o.pr x) u) (k : N.Coprime p)
    (l : auxDef_11428 v o (3 * N) j A) (L : AuxNs34 m A) (aux_sym_4369 : m.aux_sym_9612 v.V A) : aux_sym_8668 v 3 (aux_sym_9982 m m g).factorial N j (o.mat g) u := fun γ h => by
  obtain ⟨Ψ, a⟩ := f.2 _ _ u n
  obtain ⟨g₀, r, q⟩ := aux_eq_lem_1537 is h
  obtain ⟨d, d1, d2, d3⟩ := aux_sym_5006 T m v.V p G e s g Φ x I τ σ Ψ A B F (of_prime_coprime_lem_3 P i G.1 mk f n k l L.2.1 a) L aux_sym_4369 cp g₀ r
  obtain ⟨b, -, aux_sym_8407⟩ := (aux_iff_lem_387 is).1 d1.1
  obtain ⟨b', -, aux_sym_6691⟩ := (aux_iff_lem_387 is (g := g * d * g⁻¹)).1 d1.2
  obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := (l _).1 d2
  obtain rfl : b⁻¹ * γ ^ _ = w := Units.ext (aux_lem_3805 ((aux_lem_9395 (aux_eq_lem_11627 aux_sym_8407) (aux_eq_lem_12880 q _)).symm.trans aux_sym_2416))
  have := (mk σ _ _ u Ψ N j A n (C.wf _ _ _ _ n).2.2.1 a k l).2 d d1.1 _ d1.2 d3
  refine ⟨b, b', ⟨aux_sym_10111 (Dvd.intro_left _ rfl) aux_sym_3055.1, aux_sym_3055.2⟩, show aux_sym_3395 b'.1 * _ = _ * aux_sym_3395 b.1 from ?_, ?_⟩
  · rw [← aux_sym_8407, ← aux_sym_6691, ← map_mul, ← map_mul, inv_mul_cancel_right]
  · rwa [aux_sym_8407, show o.mat ((MulAut.conj g).toMonoidHom d) = _ from aux_sym_6691] at this
end
theorem of_complex_lem_799 {ι : Type} (b : Module.Basis ι ℂ (aux_sym_3583 D.n ℂ)) {h} (a : h ∈ aux_sym_13 𝔱) (k : ∀ i, ∃ l : ℤ, ad D.L ℂ h *ᵥ b i = (l : ℂ) • b i) :
    aux_sym_2428 𝔱 h := ⟨Submodule.span_mono (by rintro _ ⟨x, r, rfl⟩; exact ⟨_, Submodule.subset_span ⟨x, r, rfl⟩, rfl⟩) a, fun x l x0 q => by
  classical
  choose χ k using k
  obtain ⟨i, n⟩ := not_forall.1 (mt b.forall_coord_eq_zero_iff.1 x0)
  have := LinearMap.congr_fun (b.ext (f₁ := b.coord i ∘ₗ (ad D.L ℂ h).mulVecLin) (f₂ := (χ i : ℂ) • b.coord i) fun s => by
    by_cases z : s = i <;> simp [k, z]) x
  rw [LinearMap.comp_apply, mulVecLin_apply, q, map_smul] at this
  exact ⟨χ i, mul_right_cancel₀ n this⟩⟩
theorem ring_hom_exists_lem_2 (G : AuxStruct77 m V p) : ∃ (κ : Type) (_ : Field κ) (r : m.A V ⊤ →+* κ), aux_sym_6687 r := by
  obtain ⟨-, _, _, _, -, h⟩ := G
  haveI := h.aux_sym_9431
  refine ⟨FractionRing (m.A V ⊤ ⧸ m.aux_sym_251 V ⊤), inferInstance, (algebraMap (m.A V ⊤ ⧸ m.aux_sym_251 V ⊤) _).comp (Ideal.Quotient.mk _), fun a =>
    (map_eq_zero_iff _ (IsFractionRing.injective (m.A V ⊤ ⧸ m.aux_sym_251 V ⊤) _)).trans Ideal.Quotient.eq_zero_iff_mem, fun b => ?_⟩
  obtain ⟨a, a', -, rfl⟩ := IsFractionRing.div_surjective (A := m.A V ⊤ ⧸ m.aux_sym_251 V ⊤) b
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a'
  exact ⟨a, a', rfl⟩
theorem aux_lem_24265 {h δ} (k : M ∣ N) (t : AuxNs104 v 𝔱 N h δ) : AuxNs104 v 𝔱 M h δ := ⟨t.1, t.2.1, aux_lem_7013 k t.2.2.1, t.2.2.2⟩
theorem aux_ne_lem_28 : aux_sym_1633 fun p _ => p ≠ 3 := of_prime_lem_76 (coprime_lem_3 three_pos) fun p _ _ h => by rintro rfl; simp at h
theorem coprime_complex_eq_lem_2 (inj : auxDef_3965) (aux_sym_10046 : aux_sym_8862) (aux_sym_7530 : complexListProdDef_2) (aux_sym_5026 : aux_sym_4497) (tor : auxDef_11570) (t1 : primeComplexDef_19) (aux_sym_6360 : coprimeDef_10) (one : One D 𝔱) (ρ : aux_sym_9152 D 𝔱)
    (is : Is o 1 C 3 m) : ∃ x, o.pr x = D.y₀ ∧ m.AuxNs243 aux_sym_4014 x ∧ (aux_sym_1633 fun p v => AuxStruct77 m v.V p ∧ m.auxDef_5809 v.V ∧ m.aux_sym_3628 v.V x) ∧ aux_sym_298 fun p v =>
      ∃ δ, aux_sym_6522 v D.y₀ 𝔱 (o.mat δ) ∧ (∀ (t : ℂˣ) I τ, auxDef_1495 m v.V (t • x) I τ → m.AuxNs243 aux_sym_4014 (t • x) → ∃ s Φ, aux_sym_10325 m v.V p s δ Φ (t • x) I τ) ∧
        ∀ (N : ℕ) j A, N.Coprime p → auxDef_11428 v o (3 * N) j A → AuxNs34 m A → m.aux_sym_9612 v.V A := by
  obtain ⟨K, d, x, _, d0, aux_sym_3843, r, h⟩ := aux_sym_10046 D 𝔱 ρ C 3 T o m one three_pos dvd_rfl is
  have r' : m.AuxNs243 aux_sym_4014 x := fun i => mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic (⟨_, r i⟩ : K)).algHom K.val)
  refine ⟨x, aux_sym_3843, r', of_prime_lem_76 (aux_lem_24926 h) fun _ _ _ a => ⟨a.1, a.2.1, a.2.2.1⟩, of_prime_lem_42 (aux_lem_18178 (aux_lem_18178 (aux_lem_12906 K)
    (tor D _ 𝔱 (3 * d) one.1 (by positivity))) (aux_lem_19645 (aux_lem_22987 (aux_lem_22987 (aux_lem_24926 h) aux_ne_lem_28)
      ((aux_sym_6360 D C 3 T o m three_pos dvd_rfl is).2.2 _ 𝔱 one.1)))) ?_⟩
  rintro p v hp ⟨⟨sp, tr⟩, ⟨⟨G, -, pt, -, h⟩, aux_sym_838⟩, aux_sym_6360⟩
  have w : ∀ s i, ∃ l : ℤ, ad D.L ℂ (ρ.e (s, 1)) *ᵥ ρ.e i = (l : ℂ) • ρ.e i := fun s i =>
    ⟨if s = i.1 then 1 - i.2.1 else 0, by rw [ρ.wt]; split_ifs <;> simp⟩
  choose δ' h' using fun j : Fin T.n => tr _ (of_complex_lem_799 ρ.e (ρ.tor (ρ.J (j.cast o.can.2))) (w _))
  choose δ e using fun j => (o.inj.2 (δ' j)).2 ⟨_, (h' j).1.choose_spec⟩
  obtain rfl := funext e
  obtain ⟨κ, _, r, R⟩ := ring_hom_exists_lem_2 G
  obtain ⟨s, Φ, φ, f1, f2⟩ := h sp v.lt κ r δ R h'
  have b := aux_sym_7530 T m m v.V p κ κ r r G G R R x s δ Φ φ f1 f2
  have k : ∀ L : List (Fin T.n), let a := (L.map fun j => ρ.e (ρ.J (j.cast o.can.2), 1)).sum
      (a ∈ aux_sym_13 𝔱 ∧ ∀ i, ∃ l : ℤ, ad D.L ℂ a *ᵥ ρ.e i = (l : ℂ) • ρ.e i) ∧ AuxNs104 v 𝔱 3 a (o.mat (L.map δ).prod) := fun L => by
    induction L with
    | nil => exact ⟨⟨zero_mem _, fun i => ⟨0, by simp [aux_eq_zero_lem_1359]⟩⟩, by
        rw [List.map_nil, List.map_nil, List.prod_nil, map_one, List.sum_nil]
        refine ⟨⟨0, by simpa using aux_lem_5485 D⟩, fun a _ => one_mulVec a, aux_lem_25646, fun y k l aux_sym_3129 a b => ?_⟩
        rw [aux_eq_zero_lem_1359, zero_mulVec, eq_comm, smul_eq_zero_iff_left aux_sym_3129, Int.cast_eq_zero] at a
        rw [aux_eq_lem_8533, one_mulVec] at b
        rw [a, ← smul_left_injective ℂ aux_sym_3129 ((one_smul ℂ y).trans b), map_one, zpow_zero]⟩
    | cons j L k =>
      simp only [List.map_cons, List.sum_cons, List.prod_cons, map_mul]
      exact ⟨⟨add_mem (ρ.tor _) k.1.1, fun i => let ⟨l, a⟩ := w (ρ.J (j.cast o.can.2)) i; let ⟨l', b⟩ := k.1.2 i
        ⟨l + l', by rw [aux_sym_5935, add_mulVec, a, b, Int.cast_add, add_smul]⟩⟩, ((t1 D _ 𝔱 one.1).2 p v 3 _ _ _ _ hp aux_sym_838
          (of_complex_lem_799 ρ.e (ρ.tor _) (w _)) (of_complex_lem_799 ρ.e k.1.1 k.1.2) (aux_lem_24265 (Dvd.intro _ rfl) (h' j)) k.2).1⟩
  have ty : aux_sym_6522 v D.y₀ 𝔱 (o.mat (List.ofFn δ).prod) := by
    have := (k (List.finRange _)).2
    rwa [← Fin.sum_univ_def, ← List.ofFn_eq_map, show ∑ i : Fin T.n, ρ.e (ρ.J (i.cast o.can.2), 1) = Complex.I • aux_sym_135 D.y₀ from
      ((finCongr o.can.2).sum_comp fun j => ρ.e (ρ.J j, 1)).trans ρ.aux_sym_1338.symm] at this
  refine ⟨_, ty, b, fun N j A c l L => ?_⟩
  obtain ⟨I, τ, t⟩ := (inj T m v.V p G _).1 ((one_smul ℂˣ x).symm ▸ pt : m.aux_sym_3628 v.V ((1 : ℂˣ) • x))
  obtain ⟨s', Φ', B⟩ := b 1 I τ t ((one_smul ℂˣ x).symm ▸ r')
  exact aux_sym_5026 T m v.V p G _ _ _ _ _ _ A B L (aux_sym_6360 N j A _ c l ty)
theorem aux_lem_2265 (aux_sym_2 : aux_sym_2962.aux_sym_6966) (e2 : aux_sym_2962.complexEventuallyNhdsDef_17) : auxDef_4034 := by
  intro _ aux_sym_3795 aux_sym_9439 aux_sym_939 _ inj roots aux_sym_10046 aux_sym_7530 aux_sym_5026 aux_sym_5006 tor aux_sym_401 _ _ t1 aux_sym_6360 aux_sym_10799 aux_sym_2537 D C 𝔱 one
  obtain ⟨ρ⟩ := roots D 𝔱 one
  obtain ⟨T, o, m, is⟩ := aux_sym_8097 aux_sym_9439 C
  obtain ⟨x, aux_sym_3843, r, h1, h2⟩ := coprime_complex_eq_lem_2 inj aux_sym_10046 aux_sym_7530 aux_sym_5026 tor t1 aux_sym_6360 one ρ is
  obtain ⟨K, _, h_step_34346, fx⟩ := aux_sym_3421 is r
  obtain ⟨E, P, h3⟩ := aux_sym_3763 aux_sym_2 e2 aux_sym_3795 D
  have h := aux_lem_22987 (aux_lem_22987 (aux_lem_22987 h1 h3) (aux_lem_22987 (aux_sym_401.1 K ‹_›) aux_ne_lem_28))
    (aux_lem_22987 (aux_sym_6360 D C 3 T o m three_pos dvd_rfl is).2.1 (aux_sym_10799 D C 3 T o m three_pos dvd_rfl is))
  choose N₀ aux_sym_3759 cm using fun g : T.G => aux_sym_2537 D 3 _ three_pos dvd_rfl (aux_sym_9982 m m g).factorial_pos one.2.1
  rw [← aux_sym_3843] at h2 ⊢
  refine ⟨of_prime_lem_76 (aux_lem_22987 h (aux_lem_24926 (aux_mem_lem_972 D.n (aux_sym_3759 1)))) ?_, of_prime_lem_42 (aux_lem_18178 (aux_lem_19645 h) (aux_lem_18178 h2 (aux_lem_12906 K))) ?_⟩
  · rintro p v hp ⟨⟨⟨⟨⟨G, cp, pt⟩, i⟩, f, aux_sym_838⟩, aux_sym_6360, mk⟩, al⟩ M a σ u F n
    obtain ⟨I, τ, t⟩ := (inj T m v.V p G _).1 pt
    obtain ⟨u', wf, -⟩ := (aux_lem_419 D (auxDef_13783 C) σ _ _ u n).1
    obtain ⟨A, l, L, aux_sym_9982, -⟩ := aux_sym_6360 _ 0 (coprime_of_prime_lem hp (aux_lem_24486 a al))
    have := (cm 1 p v 0 _ 0 _ u u' hp (by simp) (by simpa using aux_lem_5485 D) (by rw [map_one]; exact aux_lem_25646) aux_sym_838 wf (aux_sym_3795 D C σ _ _ u n)).1 M a.1
      (aux_lem_8405 P i aux_sym_5006 is G cp mk (aux_lem_26791 inj G t r) (by simpa using F) (fx σ (f σ (.inl F)) x h_step_34346) n (coprime_of_prime_lem hp (aux_lem_24486 a al)) l L
        (aux_sym_939 T m v.V p G A L (aux_sym_9982 rfl (aux_lem_24486 a al))))
    exact ⟨by simpa using this, aux_sym_1308 (n := D.n) ▸ aux_sym_1396 P i⟩
  rintro p v hp ⟨⟨⟨⟨⟨G, cp, pt⟩, i⟩, f, aux_sym_838⟩, aux_sym_6360, mk⟩, ⟨δ, ty, b, aux_sym_4369⟩, sp⟩ M j a
  obtain ⟨I, τ, t⟩ := (inj T m v.V p G _).1 pt
  have key : ∀ e s g Φ k, aux_sym_10325 m v.V (p ^ e) s g Φ x I τ → aux_sym_10430 D D (p ^ k) (o.mat g) → Eqv p 3 (o.mat g) 1 →
      (∀ σ, aux_sym_3981 v.V (p ^ e) σ → ∀ a ∈ K, σ a = a) → aux_sym_491 v C (o.pr x) (p ^ e) (o.mat g) M j := fun e s g Φ k B hk ev f σ u F n => by
    obtain ⟨u', wf, -⟩ := (aux_lem_419 D (auxDef_13783 C) σ _ _ u n).1
    obtain ⟨w, N₁, n1, aux_sym_6544⟩ := Nat.exists_eq_pow_mul_and_not_dvd (aux_sym_3759 g).ne' p hp.ne_one
    have c : ∀ (N : ℕ) j, N.Coprime p → aux_sym_8668 v 3 (aux_sym_9982 m m g).factorial N j (o.mat g) u := fun N j c =>
      let ⟨A, l, L, _⟩ := aux_sym_6360 N j c; aux_lem_8405 P i aux_sym_5006 is G cp mk B F (fx σ (f σ F) x h_step_34346) n c l L (aux_sym_4369 N j A c l L)
    have := cm g p v w N₁ k _ u u' hp aux_sym_6544 hk ev aux_sym_838 wf (aux_sym_3795 D C σ _ _ u n)
    exact (iff_of_prime_lem_12 P i hp (lt_of_prime_coprime_lem hp a) (aux_sym_6375 n)).2 ⟨this.1 M (lt_of_prime_coprime_lem hp a) (c _ 0 (a.mul_left ((hp.coprime_iff_not_dvd.2 n1).symm))),
      this.2 (fun j => c 1 j (Nat.coprime_one_left p)) j⟩
  have aux_sym_5270 := key 0 _ _ _ 0 (aux_lem_26791 inj G t r) (by simpa using aux_lem_5485 D) (by rw [map_one]; exact aux_lem_25646) fun σ F =>
    f σ (.inl (by simpa using F))
  refine ⟨by simpa using aux_sym_5270, fun δ' ty' => ?_⟩
  have cc := t1 D _ 𝔱 (aux_sym_3843 ▸ one.1 : aux_sym_6058 D (o.pr x) 𝔱)
  obtain rfl := (cc.2 p v 3 _ _ _ _ hp aux_sym_838 cc.1 cc.1 ty ty').2 dvd_rfl rfl
  obtain ⟨s, Φ, B⟩ := b 1 I τ (by rwa [one_smul]) (by rwa [one_smul])
  simpa using key 1 s δ Φ _ (by simpa using B) ty.1.choose_spec ty.2.2.1 fun σ F => f σ (.inr ⟨sp, by simpa using F⟩)

end aux_sym_6671.aux_sym_3000.Q
