import Proofs.MvPolynomial.MvpolyPolyRingHomMem3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.H.AuxNs5354
open MvPolynomial aux_sym_6671.H.AuxNs991 aux_sym_6671.H.IntermediateFieldMvpolyNs44 aux_sym_6671.AuxStruct54 aux_sym_9078.aux_sym_3096
open aux_sym_9078.F (aux_sym_138)
variable {D : AuxStruct54} {C : D.AuxNs171} {ζ : ℂ} {m m' l Y n : ℕ} {K L F : Type} [Field K] [CharZero K] [Field L] [CharZero L] [IsAlgClosed L]
  [Field F] [CharZero F] [IsAlgClosed F] {Λ : aux_sym_899 C ζ m l Y} {I : AuxStruct7 C m'} {p : aux_sym_3583 D.n ℝ} {Ψ h_step_15726 : Finset K} {t : Fin n → K}
  {N e M ν : ℕ} {a : K → ℕ} {i : K →+* L} {J : L →+* ℂ} {T : Fin 1 ⊕ Fin n → L} {u : Option (Fin (C.r 3)) → L} {V : Λ.A → L}
  {s : K → Fin m'} {s' : Fin n → Fin m'} {b : Option (Fin (C.r 3)) → K}

theorem aux_lem_23163 {k : ℕ} {A B : aux_sym_5046 k ℤ} (h : aux_sym_2711 l (A * B) (B * A)) : Commute (aux_sym_3555 l A) (aux_sym_3555 l B) := by
  show (Int.castRingHom (ZMod l)).mapMatrix A * (Int.castRingHom (ZMod l)).mapMatrix B =
    (Int.castRingHom (ZMod l)).mapMatrix B * (Int.castRingHom (ZMod l)).mapMatrix A
  rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
  exact Matrix.ext fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).2 (h i j)

theorem AuxStruct23.aux_sym_283 (S : AuxStruct23 Λ I.c₀ p Ψ t N e M ν a i J T u V) (tr : ∀ P : Polynomial K, P.eval₂ i (T (.inl 0)) = 0 → P = 0) (h0 : Ψ ⊆ h_step_15726)
    (hb : ∀ o, b o ∈ h_step_15726 ∧ M * u o = i (b o)) (hV : ∀ x, V x ∈ aux_decl_700 u) {ξ : Fin m' → F} (G : aux_sym_9917 Λ F) (ok : G.AuxNs149 I ξ) (z0 : ξ I.z ≠ 0)
    (r1 : ∀ f : MvPolynomial h_step_15726 ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => ξ (s ψ.1)) f = 0)
    (r2 : ∀ o, ξ (s (b o)) = M * ξ (o.elim I.ζ (I.u false))) (aux_sym_1252 : ∀ r, ξ (s (t r)) = ξ I.z ^ a (t r) * ξ (s' r)) :
    ∃ (φ : aux_decl_700 T →+* F) (g : Λ.G), (∀ x, φ x ∈ aux_decl_700 ξ) ∧ val φ (T (.inl 0)) ^ (e * Nat.card Λ.G) = ξ I.z ∧
      (∀ r, ∃ k, val φ (up T (e * Nat.card Λ.G) r) = ξ k) ∧ (∀ ψ ∈ Ψ, val φ (N * i ψ) = N * ξ (s ψ)) ∧
      ∀ x, val φ (ν * V x) = ν * Λ.aux_sym_8248 g (G.U false) x := by
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_pow_nat_eq (ξ I.z) S.e0
  have h_step_23458 : τ ≠ 0 := fun h => z0 (by rw [← hτ, h, zero_pow S.e0.ne'])
  obtain ⟨w, hw⟩ : ∃ w : h_step_15726 ⊕ Option (Fin (C.r 3)) ⊕ Fin 1 ⊕ Fin n → L, w = Sum.elim (fun ψ : h_step_15726 => i ψ) (Sum.elim u T) := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ := ring_hom_eq_lem_4 (Polynomial.eval₂RingHom (i.comp (aux_sym_1037 (Subtype.val : h_step_15726 → K))) (T (.inl 0)))
    (Polynomial.eval₂RingHom (aux_sym_1037 fun ψ : h_step_15726 => ξ (s ψ)) τ) (fun f h => by
      have := tr (f.map (aux_sym_1037 Subtype.val)) ((Polynomial.eval₂_map _ _ _).trans h)
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
      exact Finset.sum_eq_zero fun k _ => mul_eq_zero_of_left (r1 _ ((Polynomial.coeff_map (aux_sym_1037 _) k).symm.trans
        (congrArg (·.coeff k) this))) _) (w := w)
    (w' := Sum.elim (fun ψ : h_step_15726 => ξ (s ψ)) (Sum.elim (fun o => ξ (o.elim I.ζ (I.u false))) (Sum.elim (fun _ => τ) fun r => ξ (s' r)))) (by
      subst hw
      rintro (ψ | o | r | r)
      · exact ⟨1, .C (X ψ), by simp [aux_sym_1037]⟩
      · exact ⟨M, .C (X ⟨_, (hb o).1⟩), by simp [aux_sym_1037, S.M0.ne', (hb o).2, r2]⟩
      · exact ⟨1, .X, by simp [Subsingleton.elim r 0]⟩
      · exact ⟨.X ^ (e * Nat.card Λ.G * a (t r)), .C (X ⟨_, h0 (S.tow.2.1 r)⟩), by simp [h_step_23458], by simp [aux_sym_1037, S.mon r],
          by simp only [map_pow, pow_mul _ _ (a (t r))]; simp [aux_sym_1037, aux_sym_1252, ← hτ]⟩)
  have aux_sym_3795 := aux_mem_lem_689 w
  have m1 : ∀ ψ ∈ Ψ, i ψ ∈ aux_decl_700 w ∧ val φ (i ψ) = ξ (s ψ) := fun ψ h => by
    subst hw; exact ⟨aux_sym_3795 (.inl ⟨ψ, h0 h⟩), hφ (.inl ⟨ψ, h0 h⟩)⟩
  have aux_sym_1112 : ∀ o, u o ∈ aux_decl_700 w ∧ val φ (u o) = ξ (o.elim I.ζ (I.u false)) := fun o => by
    subst hw; exact ⟨aux_sym_3795 (.inr (.inl o)), hφ (.inr (.inl o))⟩
  have aux_sym_9946 : ∀ r, T r ∈ aux_decl_700 w ∧ val φ (T r) = Sum.elim (fun _ => τ) (fun r => ξ (s' r)) r := fun r => by
    subst hw; exact ⟨aux_sym_3795 (.inr (.inr r)), hφ (.inr (.inr r))⟩
  have le : aux_decl_700 T ≤ aux_decl_700 w := fun _ => mem_of_ring_hom_lem_35 (.id L) fun r => (aux_sym_9946 r).1
  have aux_sym_6617 : ∀ x, V x ∈ aux_decl_700 w := fun x => mem_of_ring_hom_lem_35 (.id L) (fun o => (aux_sym_1112 o).1) (hV x)
  have aux_sym_6534 : ∀ x ∈ aux_decl_700 T, val (φ.comp (Subring.inclusion le)) x = val φ x := fun x h => (aux_lem_9595 _ h).trans (aux_lem_9595 φ (le h)).symm
  obtain ⟨g, hg⟩ := spec S.hm S.hz Λ S.hp S.p0 (ok.1.2 false).1 (ok.1.2 false).2.1 J (fun o => (S.ju o).1) (fun x => (S.aux_sym_9885 x).1)
    (G.j.comp φ) (fun o => (aux_sym_1112 o).1) aux_sym_6617 fun o => by
      rw [eq_of_ring_hom_lem_129, (aux_sym_1112 o).2]
      cases o
      exacts [ok.1.1, (ok.1.2 false).2.2 _]
  have e1 := (congrArg (· ^ _) ((aux_sym_6534 _ (aux_mem_lem_689 T _)).trans (aux_sym_9946 (.inl 0)).2)).trans hτ
  refine ⟨φ.comp (Subring.inclusion le), g, fun x => ?_, e1, Sum.forall.2 ⟨fun _ => ⟨_, (aux_lem_531 _ (aux_mem_lem_689 T _) _).trans e1⟩,
    fun r => ⟨_, (aux_sym_6534 _ (aux_mem_lem_689 T _)).trans (aux_sym_9946 (.inr r)).2⟩⟩, fun ψ h => ?_, fun x => ?_⟩
  · rw [← aux_sym_12, aux_sym_6534 _ x.2]
    refine mem_of_ring_hom_lem_35 (.id F) (fun k => hφ k ▸ ?_) (mem_of_ring_hom_lem_23 φ (aux_mem_lem_689 w) (le x.2) (le x.2))
    rcases k with ψ | o | r | r
    exacts [aux_mem_lem_689 _ _, aux_mem_lem_689 _ _, aux_mem_lem_2315 S.e0 (hτ ▸ aux_mem_lem_689 _ _), aux_mem_lem_689 _ _]
  · rw [aux_sym_6534 _ (S.aux_mem_lem_948 h), aux_lem_585 φ (natCast_mem _ _) (m1 ψ h).1, aux_eq_lem_4, (m1 ψ h).2]
  · rw [aux_sym_6534 _ (S.aux_sym_9885 x).2, aux_lem_585 φ (natCast_mem _ _) (aux_sym_6617 x), aux_eq_lem_4]
    exact congrArg _ (G.j.injective (((eq_of_ring_hom_lem_129 φ G.j _).symm.trans (hg x)).trans (ok.2 false _).symm))

theorem AuxStruct23.aux_decl_370 (S : AuxStruct23 Λ I.c₀ p Ψ t N e M ν a i J T u V) (aux_sym_6922 : auxDef_5028) (aux_sym_939 : auxDef_3080) (pu : mvpolyPolyAlgHomDef_34) (aux_sym_8147 : aux_sym_6671.N.auxDef_9151) (aux_sym_1814 : auxDef_2716 C)
    {x} {k : AuxStruct297} [NumberField k] {y : Fin m' → k} {U N₀ v} {P NF j : ℕ} (loc : aux_sym_6738 I ζ x fun i => y i) (ad : auxDef_4041 D U (x false))
    (pr : D.AuxNs244 U N₀ v) (lp : l.Prime) (z0 : (y I.z : ℂ) ≠ 0) {O : ValuationSubring ℂ} (aux_sym_10865 : ∀ i, (y i : ℂ) ∈ O)
    (aux_sym_9748 : ∀ ψ ∈ Ψ, a ψ ≤ P ∧ O.valuation (y (s ψ)) = O.valuation (y I.z) ^ a ψ) {π : k} (h_step_36118 : O.valuation π < 1)
    (aux_sym_4537 : ∀ z ∈ k, O.valuation z < 1 → O.valuation z ≤ O.valuation π) (aux_sym_6534 : O.valuation (y I.z) = O.valuation π ^ j) (aux_sym_6083 : ¬ l ∣ j)
    (fr : ∀ O : ValuationSubring ℂ, O.valuation (NF : ℂ) = 1 → (∀ c, aux_sym_138 (C.θ 3) I.c₀ p c ∈ O) →
      (∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, aux_sym_138 (C.θ 3) I.c₀ p c) = 1) →
      ∀ ω ω', (∀ a, O.valuation (Λ.U I.c₀ p (a, ω) - Λ.U I.c₀ p (a, ω')) < 1) → ω = ω')
    (u1 : O.valuation ((N * M * ν * NF : ℕ) : ℂ) = 1) (aux_sym_8753 : O.valuation ((e * Nat.card Λ.G : ℕ) : ℂ) = 1)
    (aux_sym_10939 : O.valuation ((N * (e * Nat.card Λ.G * P).factorial : ℕ) : ℂ) = 1)
    (top : ∀ x x', V x ≠ V x' → ∃ (Q : Polynomial (MvPolynomial _ ℤ)) (μ : _ →₀ ℕ), Q.eval₂ (aux_sym_1037 T) (ν * (V x - V x')) = 0 ∧
      μ.degree = (Q.coeff 0).totalDegree ∧ O.valuation (((∏ i, (μ i).factorial : ℕ) * (Q.coeff 0).coeff μ).natAbs : ℂ) = 1)
    {ξ : Fin m' → F} (G : aux_sym_9917 Λ F) (ev : aux_decl_700 ξ →+* ℂ) (gt : G.aux_sym_2406 I (val ev) x) (hy : ∀ i, val ev (ξ i) = y i) (mU : ∀ x, G.U false x ∈ aux_decl_700 ξ)
    (φ : aux_decl_700 T →+* F) (g : Λ.G) (aux_sym_1305 : ∀ x, φ x ∈ aux_decl_700 ξ) (f1 : val φ (T (.inl 0)) ^ (e * Nat.card Λ.G) = ξ I.z)
    (f2 : ∀ r, ∃ k, val φ (up T (e * Nat.card Λ.G) r) = ξ k) (aux_sym_2616 : ∀ ψ ∈ Ψ, val φ (N * i ψ) = N * ξ (s ψ))
    (aux_sym_9157 : ∀ x, val φ (ν * V x) = ν * Λ.aux_sym_8248 g (G.U false) x) : ∃ s : Finset (aux_decl_700 ξ), ∀ (τ : F ≃+* F) g, (∀ i, τ (ξ i) = ξ i) →
      (∀ a ∈ s, O.valuation (val ev (τ a - a)) < 1) → (∀ a, τ (G.U false a) = Λ.aux_sym_8248 g (G.U false) a) → aux_sym_1951 Λ (aux_sym_3555 l v) g := by
  classical
  have nz : ∀ {r : ℕ}, O.valuation (r : ℂ) = 1 → (r : ℂ) ≠ 0 := fun h => O.valuation.ne_zero_iff.1 (h.trans_ne one_ne_zero)
  have h_step_46250 := aux_lem_24080 (dvd_mul_right _ _) aux_sym_10939
  have h_step_5294 := nz (aux_lem_24080 (a := ν) ⟨N * M * NF, by ring⟩ u1)
  have aux_sym_3336 : j ≠ 0 := by rintro rfl; exact aux_sym_6083 (dvd_zero l)
  obtain ⟨q, hq⟩ : ∃ q : aux_decl_700 T →+* ℂ, ∀ b ∈ aux_decl_700 T, val q b = val ev (val φ b) := ⟨ev.comp (φ.codRestrict _ aux_sym_1305), fun b h => by
    rw [aux_lem_9595 _ h, aux_lem_9595 φ h, aux_lem_9595 ev (aux_sym_1305 _)]; rfl⟩
  have aux_sym_2538 : ∀ (O : ValuationSubring ℂ), (∀ i, (y i : ℂ) ∈ O) → ∀ b : aux_decl_700 T, q b ∈ O := fun O h b => by
    rw [← aux_sym_12, hq _ b.2, aux_sym_12]
    exact aux_iff_lem_131.1 (mem_of_ring_hom_lem_23 ev (aux_mem_lem_689 ξ) (aux_sym_1305 b) (aux_sym_1305 b)) O fun i => hy i ▸ h i
  have aux_sym_4055 : ∀ b : aux_decl_700 T, IsAlgebraic ℚ (q b) := fun b => IsIntegral.isAlgebraic ((aux_sym_10118 (algebraMap ℚ ℂ)).2 fun O h => aux_sym_2538 O (fun i =>
    (aux_sym_10118 (algebraMap ℚ ℂ)).1 ((Algebra.IsIntegral.isIntegral (R := ℚ) (y i)).map k.val) O h) b)
  have aux_sym_1323 : val q (T (.inl 0)) ^ (e * Nat.card Λ.G) = y I.z := by
    rw [hq _ (aux_mem_lem_689 T _), ← hy, ← f1, aux_lem_9595 φ (aux_mem_lem_689 T _), aux_lem_531 ev (aux_sym_1305 _)]
  have t0 : val q (T (.inl 0)) ≠ 0 := fun h => z0 (by rw [← aux_sym_1323, h, zero_pow S.e0.ne'])
  have aux_sym_4257 : ∀ ψ ∈ Ψ, val q (N * i ψ) = N * y (s ψ) := fun ψ h => by
    rw [hq _ (S.aux_mem_lem_948 h), aux_sym_2616 ψ h, aux_lem_585 ev (natCast_mem _ _) (aux_mem_lem_689 ξ _), aux_eq_lem_4, hy]
  have h_step_46092 : ∀ z, val ev (ν * G.U false z) = ν * Λ.U I.c₀ (x false) z := fun z => by
    rw [aux_lem_585 ev (natCast_mem _ _) (mU z), aux_eq_lem_4, gt]
  have aux_sym_9620 : ∀ z, val q (ν * V z) = ν * Λ.aux_sym_8248 g (Λ.U I.c₀ (x false)) z := fun z => by rw [hq _ (S.aux_sym_9885 z).2, aux_sym_9157]; exact h_step_46092 _
  obtain ⟨W, hW⟩ := aux_sym_94 (aux_decl_700 T).subtype Subtype.val_injective q O (aux_sym_2538 O aux_sym_10865)
  have lt : ∀ b ∈ aux_decl_700 T, W.valuation b < 1 ↔ O.valuation (val q b) < 1 := fun b h => aux_lem_9595 q h ▸ (hW ⟨b, h⟩).2
  have un : ∀ {r : ℕ}, O.valuation (r : ℂ) = 1 → W.valuation (r : L) = 1 := fun {r} h =>
    ((W.valuation_le_one_iff _).2 (natCast_mem W r)).eq_or_lt.resolve_right fun l =>
      (aux_eq_lem_4 q r ▸ (lt _ (natCast_mem _ r)).1 l).ne h
  have hψ := (S.tow.2.2.2 L i).2 _ T (.inl 0) .inr O q W P _ S.bas Nat.card_pos (fun r => ⟨nofun, S.mon r⟩)
    (fun b => ⟨aux_sym_2538 O aux_sym_10865 b, hW b⟩) t0 ((pow_lt_one_iff_of_nonneg zero_le' S.e0.ne').1 (by
      rw [← map_pow, aux_sym_1323, aux_sym_6534]; exact pow_lt_one₀ zero_le' h_step_36118 aux_sym_3336)) aux_sym_10939 fun ψ h => ⟨(aux_sym_9748 ψ h).1, by
        rw [aux_sym_4257 ψ h, map_mul, h_step_46250, one_mul, (aux_sym_9748 ψ h).2, ← aux_sym_1323, map_pow, ← pow_mul]⟩
  have cyc := fun y z => S.aux_decl_229 (y := y) (z := z) pu (fun r => (hW ⟨_, aux_mem_lem_689 T r⟩).1)
    (S.aux_sym_4978 aux_sym_8147 (fun O h ψ b => ⟨_, hψ O h ψ b⟩) fr (un u1)) (un aux_sym_8753) fun z z' h => (top z z' h).imp fun Q h => h.imp fun μ h =>
      ⟨h.1, h.2.1, fun l => l.ne (by
        have := un h.2.2
        generalize (_ * _ : ℤ) = c at this ⊢
        obtain ⟨c, rfl | rfl⟩ := c.eq_nat_or_neg <;> simpa using this)⟩
  have fix : ∀ ι : L ≃ₐ[AuxNs187 (up T (e * Nat.card Λ.G))] L, (∀ ψ ∈ Ψ, val q (ι (N * i ψ)) = val q (N * i ψ)) → ∀ ψ ∈ Ψ, ι (i ψ) = i ψ :=
    fun ι h => S.aux_sym_7366 ι (S.aux_sym_5490 ι (eq_of_alg_hom_lem_170 ι)) (val q · = 0) (fun b c d f h => by rw [aux_lem_585 q c f, h, zero_mul])
      (fun ψ b => (aux_lem_432 q (mem_of_alg_hom_lem_18 S.e0 ι _ (S.aux_mem_lem_948 b)) (S.aux_mem_lem_948 b)).trans (sub_eq_zero.2 (h ψ b))) fun ψ b => by
        rw [aux_lem_585 q (natCast_mem _ _) (S.aux_mem_lem_948 b), aux_eq_lem_4, aux_sym_4257 ψ b]
        exact mul_ne_zero (nz h_step_46250) (mul_ne_zero (nz h_step_46250) (O.valuation.ne_zero_iff.1
          ((aux_sym_9748 ψ b).2.trans_ne (pow_ne_zero _ (O.valuation.ne_zero_iff.2 z0)))))
  have aux_sym_5829 : ∀ (ι : L ≃ₐ[AuxNs187 (up T (e * Nat.card Λ.G))] L) γ h, (∀ z, ι (V z) = Λ.aux_sym_8248 γ V z) →
      (∀ z, val q (ι (ν * V z)) = ν * Λ.aux_sym_8248 (h * g) (Λ.U I.c₀ (x false)) z) → g * γ * g⁻¹ = h := fun ι γ h b c =>
    mul_inv_eq_iff_eq_mul.2 (Subtype.ext (Equiv.ext fun ω => aux_decl_955 Λ (loc.2 false).1 (loc.2 false).2.1 fun d =>
      mul_left_cancel₀ h_step_5294 ((aux_sym_9620 (d, γ.1 ω)).symm.trans (.trans (by rw [map_mul, map_natCast, b]; rfl) (c (d, ω))))))
  obtain ⟨σ, s1, s2, aux_sym_7098⟩ := aux_sym_939 k O _ π _ l _ j lp S.e0 (y I.z).2 π.2 (fun h => by
    rw [h, map_zero, zero_pow aux_sym_3336] at aux_sym_6534; exact z0 (O.valuation.zero_iff.1 aux_sym_6534)) h_step_36118 aux_sym_4537 aux_sym_6534 aux_sym_6083 aux_sym_8753 aux_sym_1323
  obtain ⟨ι₀, h₀⟩ := aux_sym_4629 S.e0 S.bas q σ.toRingHom fun r => (f2 r).elim fun c h => by
    rw [hq _ (aux_lem_4302 r), h, hy]; exact s2 _ (y c).2
  obtain ⟨γ₀, a₀⟩ := S.aux_sym_47 (ι₀ : L →+* L) (fix ι₀ fun ψ b => (h₀ _ (S.aux_mem_lem_948 b)).symm.trans (by
    rw [aux_sym_4257 ψ b]; exact s2 _ (mul_mem (natCast_mem k N) (y _).2)))
  have h_step_22281 : σ ζ = ζ := loc.1 ▸ s2 _ (y _).2
  obtain ⟨w, mk⟩ := aux_sym_6922 D C ζ S.hz σ I.c₀ _ (loc.2 false).1 _ (loc.2 false).1 (loc.2 false).2.1 h_step_22281 fun c =>
    (loc.2 false).2.2 c ▸ s2 _ (y _).2
  obtain ⟨h, r1, r2⟩ := Λ.aux_sym_7594 σ _ _ w h_step_22281 mk
  have e₀ := aux_sym_5829 ι₀ γ₀ h a₀ fun z => (h₀ _ (S.aux_sym_9885 z).2).symm.trans (by
    rw [aux_sym_9620, map_mul, map_natCast]; exact congrArg _ (r2 _ _ _))
  have m₀ : (ι₀, γ₀) ∈ S.H W := ⟨fun b c => (lt _ (sub_mem (mem_of_alg_hom_lem_18 S.e0 ι₀ b c) c)).2 (by
    rw [aux_lem_432 q (mem_of_alg_hom_lem_18 S.e0 ι₀ b c) c, ← h₀ b c, aux_lem_9595 q c]; exact s1 _ (aux_sym_4055 _) (aux_sym_2538 O aux_sym_10865 _)), a₀⟩
  obtain ⟨r, E, lE, hE⟩ := Nat.exists_eq_pow_mul_and_not_dvd S.e0.ne' l lp.ne_one
  have good : ∀ z ∈ S.H W, aux_sym_1951 Λ (aux_sym_3555 l v) (g * z.2 * g⁻¹) := fun z hz => by
    have aux_sym_5495 := fun ι => aux_mem_lem_2315 (T := T) S.e0 (S.aux_decl_401 ι ▸ one_mem _)
    have one := ((aux_lem_531 q (aux_sym_5495 z.1) _).symm.trans (congrArg _ (S.aux_decl_401 z.1))).trans (aux_lem_319 q)
    obtain ⟨c, hc⟩ := aux_sym_7098 (val q (z.1 (T (.inl 0)) / T (.inl 0)) ^ E) r (by rw [pow_right_comm, one, one_pow])
      (by rw [← pow_mul, mul_comm E, ← hE, one])
    have : val q (ι₀ (T (.inl 0)) / T (.inl 0)) = σ (val q (T (.inl 0))) / val q (T (.inl 0)) := eq_div_of_mul_eq t0 (by
      rw [← aux_lem_585 q (aux_sym_5495 ι₀) (aux_mem_lem_689 T _), div_mul_cancel₀ _ (S.bas.1.ne_zero _)]; exact (h₀ _ (aux_mem_lem_689 T _)).symm)
    have := cyc _ _ hz m₀ (k := E) (s := c) ((lt _ (sub_mem (pow_mem (aux_sym_5495 _) _) (pow_mem (aux_sym_5495 _) _))).2 (by
      rw [aux_lem_432 q (pow_mem (aux_sym_5495 _) _) (pow_mem (aux_sym_5495 _) _), aux_lem_531 q (aux_sym_5495 _), aux_lem_531 q (aux_sym_5495 _), hc, this, sub_self, map_zero]
      exact zero_lt_one))
    exact ⟨E, lE, by
      rw [← map_pow, conj_pow, this, ← conj_pow, e₀, map_pow, r1]
      exact (aux_lem_23163 (aux_sym_1814 σ _ w U N₀ v mk ad pr l lp.pos)).pow_left c⟩
  have := (aux_lem_14875 S.e0 S.bas).isAlgebraic_field
  have := aux_sym_6671.N.aux_sym_2496 (K := AuxNs187 (up T (e * Nat.card Λ.G))) (L := L)
  obtain ⟨B, hB⟩ := (⟨alg_hom_lem_107 (K := AuxNs187 (up T (e * Nat.card Λ.G))) V
    {f | ∃ γ, (∀ z, f z = Λ.aux_sym_8248 γ V z) ∧ ¬ aux_sym_1951 Λ (aux_sym_3555 l v) (g * γ * g⁻¹)}ᶜ⟩ :
    IsClosed {ι : L ≃ₐ[AuxNs187 (up T (e * Nat.card Λ.G))] L | ∃ γ, (∀ z, ι (V z) = Λ.aux_sym_8248 γ V z) ∧ ¬ aux_sym_1951 Λ (aux_sym_3555 l v) (g * γ * g⁻¹)}).isCompact.elim_finite_subcover
    (fun b : aux_decl_700 T => {ι | ¬ W.valuation (ι b - b) < 1}) (fun b => aux_sym_6671.N.aux_sym_904 b.1 {z | ¬ W.valuation (z - b) < 1})
    fun ι ⟨γ, b, c⟩ => by_contra fun d => c (good (ι, γ) ⟨fun z hz => not_not.1 fun f => d (Set.mem_iUnion.2 ⟨⟨z, hz⟩, f⟩), b⟩)
  refine ⟨B.image fun b => ⟨φ b, aux_sym_1305 b⟩, fun τ γ b c d => by_contra fun aux_sym_8494 => ?_⟩
  obtain ⟨ι, hι⟩ := aux_sym_4629 S.e0 S.bas φ τ.toRingHom fun r => (f2 r).elim fun c h => h ▸ b c
  replace hι : ∀ z ∈ aux_decl_700 T, val φ (ι z) = τ (val φ z) := fun z h => (hι z h).symm
  obtain ⟨γ', a'⟩ := S.aux_sym_47 (ι : L →+* L) (fix ι fun ψ h => by
    rw [hq _ (mem_of_alg_hom_lem_18 S.e0 ι _ (S.aux_mem_lem_948 h)), hq _ (S.aux_mem_lem_948 h), hι _ (S.aux_mem_lem_948 h), aux_sym_2616 ψ h, map_mul, map_natCast, b])
  have e' := aux_sym_5829 ι γ' γ a' fun z => by
    rw [hq _ (mem_of_alg_hom_lem_18 S.e0 ι _ (S.aux_sym_9885 z).2), hι _ (S.aux_sym_9885 z).2, aux_sym_9157, map_mul, map_natCast, aux_sym_899.aux_sym_8248, d]; exact h_step_46092 _
  obtain ⟨z, hz, f⟩ := Set.mem_iUnion₂.1 (hB (a := ι) ⟨γ', a', e' ▸ aux_sym_8494⟩)
  have aux_sym_7331 := mem_of_alg_hom_lem_18 S.e0 ι _ z.2
  refine f ((lt _ (sub_mem aux_sym_7331 z.2)).2 ?_)
  rw [hq _ (sub_mem aux_sym_7331 z.2), aux_lem_432 φ aux_sym_7331 z.2, hι _ z.2, aux_sym_12]
  exact c _ (Finset.mem_image_of_mem _ hz)

end aux_sym_6671.H.AuxNs5354
