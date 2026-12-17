import Proofs.MvPolynomial.MvpolySubgroupComplexMem
import Proofs.MvPolynomial.MvpolyMatrixSubgroupIff

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace aux_sym_4729.AuxNs6415.AuxNs2935
open aux_sym_6671 aux_sym_4729.K aux_sym_4729.U.aux_sym_3755 AuxNs6332 AuxNs6211 U.AuxStruct4 MvPolynomial
attribute [local irreducible] A

theorem aux_sym_6886 {σ : Type} {P : MvPolynomial σ ℂ} {x y : ℕ} (p : AuxNs30 x P) (l : x ≤ y) : AuxNs30 y P := ⟨p.1.trans l, fun i => aux_lem_27089 (p.2 i) l⟩
section
variable {D : AuxStruct54} {M k r j N m c : ℕ} {θ : aux_sym_3583 D.n ℝ → Fin r → ℂ} {𝒯 : Finset (Finset (Fin r))} {Γ : Subgroup (aux_sym_5527 D.n)}
theorem of_complex_card_lem_4 (g2 : complexCardDef_8) (aux_sym_6920 : auxDef_1129) (aux_sym_8374 : aux_sym_2533) {F : ℕ → ℕ} (g : AuxStruct114 F) {R : ℕ} (b : aux_sym_6058 R) {ι : Type} {_ : Fintype ι} {Z : aux_sym_3583 D.n ℝ → ι → ℂ}
    {η : aux_sym_3583 D.n ℝ → Fin m → ℂ} {r' l n : ℕ} {aux_sym_2771 : Fin r' → aux_sym_2504 D.L D.y₀ → ℂ} {θ' : Fin n → aux_sym_2504 D.L D.y₀ → ℂ} {h_step_41925 a ζ ζ₁}
    (d1 : aux_sym_7604 ((aux_sym_6872 g b).aux_sym_326 20) (complexDef_366 D.X η Z)) (ch : AuxStruct68 D η aux_sym_2771 h_step_41925 1 l a) (aux_sym_4725 : AuxNs262 D.X η fun y => AuxNs283 a (η y)) (aux_sym_5959 : AuxNs262 D.X Z h_step_41925) (x : aux_sym_298.AuxStruct68 D)
    (li : AnalyticOnNhd ℂ (fun v => η (x.pt v)) x.Ω ∧ complex_aux_2 x.Ω (fun v => η (x.pt v)) ∧ complexDef_2 x.Ω fun v => η (x.pt v))
    (d2 : aux_sym_7604 ((aux_sym_6872 g b).aux_sym_326 20) (· ∈ aux_sym_10149 D.X fun y => AuxNs283 a (η y))) (n1 : m ≤ (aux_sym_6872 g b).aux_sym_326 20) (aux_sym_6544 : Fintype.card ι ≤ (aux_sym_6872 g b).aux_sym_326 20)
    (aux_sym_1186 : l ≤ (aux_sym_6872 g b).aux_sym_326 20) (mG : MvpolyComplexCardStruct2 D.L D.y₀ aux_sym_2771 Γ ((aux_sym_6872 g b).aux_sym_326 20) ζ) (f : Fin n ≃ ι) (aux_sym_4544 : MvpolyComplexCardStruct2 D.L D.y₀ θ' (D.aux_sym_5807 M) ((aux_sym_6872 g b).aux_sym_326 20) ζ₁)
    (aux_sym_6327 : ∀ y ∈ D.X, aux_decl_194 D.L D.y₀ θ' {y} = aux_sym_10149 {y} fun x => Z x ∘ f) : AuxNs21 D.L D.y₀ aux_sym_2771 Γ M ((aux_sym_6872 g b).aux_sym_326 40) := by
  have e1 : A 1 ((aux_sym_6872 g b).aux_sym_326 20) ≤ (aux_sym_6872 g b).aux_sym_326 25 := (aux_sym_4865 g b 20 1 le_rfl).trans (aux_sym_6872 g b).up
  have e2 : A 90 ((aux_sym_6872 g b).aux_sym_326 25) ≤ (aux_sym_6872 g b).aux_sym_326 35 := (aux_sym_4865 g b 25 10 le_rfl).trans (aux_sym_6872 g b).up
  have aux_sym_7858 : A 9 ((aux_sym_6872 g b).aux_sym_326 35) ≤ (aux_sym_6872 g b).aux_sym_326 36 := (aux_sym_4865 g b 35 1 le_rfl).trans (aux_sym_6872 g b).up
  have aux_sym_755 : A 20 ((aux_sym_6872 g b).aux_sym_326 36) ≤ (aux_sym_6872 g b).aux_sym_326 39 := (aux_sym_4865 g b 36 3 le_rfl).trans (aux_sym_6872 g b).up
  have aux_sym_6595 : A 9 ((aux_sym_6872 g b).aux_sym_326 39) ≤ (aux_sym_6872 g b).aux_sym_326 40 := (aux_sym_4865 g b 39 1 le_rfl).trans (aux_sym_6872 g b).up
  have : aux_sym_2733 (aux_sym_6872 g b) m 20 := ⟨n1⟩
  have : aux_sym_2733 (aux_sym_6872 g b) (Fintype.card ι) 20 := ⟨aux_sym_6544⟩
  have : aux_sym_2733 (aux_sym_6872 g b) l 20 := ⟨aux_sym_1186⟩
  have : aux_sym_2733 (aux_sym_6872 g b) r' 20 := ⟨mG.card⟩
  obtain ⟨a', x1, aux_sym_9368⟩ := mvpoly_complex_mem_of_card_lem x li.1 li.2.1 li.2.2 ch.hom.1 ch.hom.2 aux_sym_4725 ((aux_sym_6872 g b).aux_sym_8675 25) (aux_sym_5 _ _ _) (aux_sym_5 _ _ _) (aux_sym_5 _ _ _)
    (P.aux_lem_13039 (aux_sym_3763 ((aux_sym_6872 g b).aux_sym_8675 20) (aux_sym_5 _ _ _) aux_sym_6544 d1) e1) (P.aux_lem_13039 d2 (aux_sym_6872 g b).up)
  have d3 := aux_sym_6920 _ ι (Fin r') D.X Z h_step_41925 _ ((aux_sym_6872 g b).aux_sym_8675 36) (aux_sym_5 _ _ _) (P.aux_lem_13039 (g2 D (Fin m) ι r' η aux_sym_2771 h_step_41925 1 l a' Z _ ⟨ch.cone,
    ⟨one_pos, fun m => (x1 m).1⟩, fun y u => G.aux_lem_29024 (ch.par y u) (aux_sym_9368 y u), ch.inv⟩ ((aux_sym_6872 g b).aux_sym_8675 35) (aux_sym_5 _ _ _) (fun m => aux_sym_6886 (x1 m).2 e2)
    (P.aux_lem_13039 d1 (aux_sym_6872 g b).up)) aux_sym_7858) aux_sym_5959
  obtain ⟨ξ, aux_sym_7014, aux_sym_619⟩ := aux_sym_8374 _ ((aux_sym_6872 g b).aux_sym_8675 39)
  refine ⟨n, θ', ξ, {P | (∀ i, AuxNs30 ((aux_sym_6872 g b).aux_sym_326 39) (P i)) ∧ ∀ y ∈ D.X, ∀ t : ℂ, t ≠ 0 → ∃ t' : ℂ, AuxNs283 P (t • h_step_41925 y) = t' • (Z y ∘ f)},
    aux_lem_2986 (aux_sym_619 _ _ _ _ _ _ _ (aux_lem_2986 mG (aux_sym_6872 g b).up)) aux_sym_6595, aux_iff_lem_1339.1 (aux_lem_2986 (aux_sym_619 _ _ _ _ _ _ _ (aux_lem_2986 aux_sym_4544 (aux_sym_6872 g b).up)) aux_sym_6595),
    fun P h i => ⟨aux_sym_6886 (h.1 i) (aux_sym_6872 g b).up, fun d => aux_sym_7014 _ ((h.1 i).2 d)⟩, fun y u x v => ?_⟩
  obtain ⟨z, rfl : z = y, t, t0, rfl⟩ := (ch.cone y u).le v
  obtain ⟨P, p1, p2, aux_sym_838⟩ := d3 _ ⟨z, u, t, t0, rfl⟩
  exact ⟨fun P h => (h.2 z u t t0).elim fun t' e => (eq_or_ne t' 0).imp (fun o => by rw [e, o, zero_smul]) fun o => (aux_sym_6327 z u).ge ⟨z, rfl, t', o, e⟩,
    P ∘ f, ⟨fun i => aux_sym_6886 (p1 _) aux_sym_755, fun y u t o => by
      obtain ⟨t', e⟩ := aux_sym_838 y u t o
      exact ⟨t', funext fun i => congrFun e (f i)⟩⟩,
    fun h => p2 (funext (f.surjective.forall.2 fun i => congrFun h i))⟩
variable (M0 : 0 < M) (aux_sym_7414 : 3 ∣ M) (B : D.Base M θ 𝒯) (wt : AuxStruct23.aux_sym_7418 D M θ k)
include M0 aux_sym_7414 B wt
theorem aux_sym_806 (aux_sym_5923 : aux_sym_8754) (re : auxDef_9754) (aux_sym_5355 : complexDef_479) (one : ∀ T ∈ 𝒯, T.card = 1) (le : D.aux_sym_5807 M ≤ D.aux_sym_5807 1) (z : aux_sym_6058 c) (l : r + 1 + 0 ≤ c) (l' : k ≤ c)
    (aux_sym_8322 : aux_sym_7604 c (· ∈ aux_sym_10149 D.X θ)) : ∃ (n : ℕ) (f : Fin n ≃ {p : Fin r // {p} ∈ 𝒯} × (Fin r ⊕ Fin 0)) (θ' : Fin n → aux_sym_2504 D.L D.y₀ → ℂ) (ζ : ℂ),
      MvpolyComplexCardStruct2 D.L D.y₀ θ' (D.aux_sym_5807 M) (A 20 (A 1 c)) ζ ∧ ∀ y ∈ D.X, aux_decl_194 D.L D.y₀ θ' {y} = aux_sym_10149 {y} fun x => aux_sym_529 𝒯 1 (θ x) Fin.elim0 ∘ f := by
  obtain ⟨c2, p2, aux_sym_6212⟩ := AuxNs6211.AuxNs2935.triv (D := D) (M := M) (k := k) (j := 1) (θ := θ) z
  have aux_sym_10091 : 65536 ≤ A 1 c := Nat.le_trans z (AuxNs6211.AuxNs2935.aux_sym_966 c)
  obtain ⟨ζ, aux_sym_5355⟩ := aux_sym_5355 (A 1 c) aux_sym_10091
  obtain ⟨n, l₂, ⟨e⟩⟩ := AuxNs6211.AuxNs2935.aux_sym_9503 (𝒯 := 𝒯) (j := 1) (m := 0) z l l'
  obtain ⟨θ', aux_sym_4544, aux_sym_6327⟩ := @aux_sym_5355 D (D.aux_sym_5807 M) le (k * (1 + 1)) _ (_) (fun y => aux_sym_529 𝒯 1 (θ y) Fin.elim0) n e (Nat.mul_pos wt.1 two_pos) l₂
    (aux_sym_5923 D M k r θ 𝒯 M0 aux_sym_7414 B wt one 1 1 0 (fun _ _ => Fin.elim0) _ 0 _ c one_pos z l aux_sym_8322 p2 c2 aux_sym_6212)
    (re D M k r θ 𝒯 M0 aux_sym_7414 B wt one 1 1 0 (fun _ _ => Fin.elim0) _ 0 one_pos c2)
  exact ⟨n, e, θ', ζ, aux_sym_4544, aux_sym_6327⟩
theorem aux_sym_5928 (aux_sym_7230 : auxDef_6410) (sh : complexDef_381) {F : ℕ → ℕ} {R R' : ℕ} (Q : aux_sym_6445.aux_sym_2117 F D R) (h : R ≤ R') (v : aux_sym_10278.AuxNs5727 D Γ R') (le : Γ ≤ D.aux_sym_5807 M)
    (i0 : Γ.relIndex (D.aux_sym_5807 M) ≠ 0) (z : aux_sym_6058 c) (l₁ : D.n ≤ c) (l₂ : r ≤ c) (l₃ : k ≤ c) (l₄ : A 1 c ≤ j) :
    ∃ m ≤ F R' * (k * j + 1) ^ W.aux_decl_190 D, ∃ (u : _ → Fin (Γ.relIndex (D.aux_sym_5807 M)) → Fin m → ℂ), ∃ o,
      aux_sym_8690 D M (k * j) u Γ o ∧ AuxNs2654 D Γ (k * j) (u · o) :=
  sh D M (k * j) _ Γ le aux_sym_7414 i0 (fun n f => Q.dim R' h Γ _ n f v)
    (aux_sym_7230 D M k r θ 𝒯 M0 aux_sym_7414 B wt Γ le c _ z l₁ l₂ l₃ (l₄.trans (Nat.le_mul_of_pos_left j wt.1)))
theorem mid (aux_sym_1771 : aux_sym_298.auxDef_11976) (aux_sym_7230 : auxDef_6410) (aux_sym_5923 : aux_sym_8754) (re : auxDef_9754) (aux_sym_5355 : complexDef_479) (sh : complexDef_381) (aux_sym_10448 : auxDef_2703) (aux_sym_5153 : complexDef_13) (aux_sym_2825 : complexNormCardDef) (g1 : complexDef_301) (g2 : complexCardDef_8)
    (aux_sym_6920 : auxDef_1129) (aux_sym_8374 : aux_sym_2533) {F : ℕ → ℕ} (g : AuxStruct114 F) {R : ℕ} (b : aux_sym_6058 R) (one : ∀ T ∈ 𝒯, T.card = 1) (le : ∀ a, a ∣ M → D.aux_sym_5807 M ≤ D.aux_sym_5807 a)
    (Q : aux_sym_6445.aux_sym_2117 F D ((aux_sym_6872 g b).aux_sym_326 1)) (aux_sym_9982 : AuxNs73 D.L D.y₀ Γ R) (l : M ≤ R) (l' : D.n ≤ R) (n1 : r ≤ (aux_sym_6872 g b).aux_sym_326 2) (aux_sym_6544 : k ≤ (aux_sym_6872 g b).aux_sym_326 2)
    (aux_sym_8322 : aux_sym_7604 ((aux_sym_6872 g b).aux_sym_326 9) (· ∈ aux_sym_10149 D.X θ)) {s r' : ℕ} {Θ : Fin r' → aux_sym_2504 D.L D.y₀ → ℂ} {ζ : ℂ} (hs : s ≤ R)
    (mG : MvpolyComplexCardStruct2 D.L D.y₀ Θ (Γ ⊓ D.aux_sym_5807 M) s ζ) : AuxNs21 D.L D.y₀ Θ (Γ ⊓ D.aux_sym_5807 M) M ((aux_sym_6872 g b).aux_sym_326 40) := by
  have e0 : A 1 ((aux_sym_6872 g b).aux_sym_326 2) ≤ (aux_sym_6872 g b).aux_sym_326 3 := (aux_sym_4865 g b 2 1 le_rfl).trans (aux_sym_6872 g b).up
  have e1 : A 20 ((aux_sym_6872 g b).aux_sym_326 12) ≤ (aux_sym_6872 g b).aux_sym_326 15 := (aux_sym_4865 g b 12 3 le_rfl).trans (aux_sym_6872 g b).up
  have e2 : A 9 ((aux_sym_6872 g b).aux_sym_326 15) ≤ (aux_sym_6872 g b).aux_sym_326 20 := (aux_sym_4865 g b 15 1 le_rfl).trans (aux_sym_6872 g b).up
  have aux_sym_7858 : A 1 ((aux_sym_6872 g b).aux_sym_326 15) ≤ (aux_sym_6872 g b).aux_sym_326 16 := (aux_sym_4865 g b 15 1 le_rfl).trans (aux_sym_6872 g b).up
  have aux_sym_755 : A 20 (A 1 ((aux_sym_6872 g b).aux_sym_326 15)) ≤ (aux_sym_6872 g b).aux_sym_326 20 := (aux_sym_4865 g b 16 3 aux_sym_7858).trans (aux_sym_6872 g b).up
  have aux_sym_9322 : aux_sym_7604 ((aux_sym_6872 g b).aux_sym_326 15) (· ∈ aux_sym_10149 D.X θ) := P.aux_lem_13039 aux_sym_8322 (aux_sym_6872 g b).up
  obtain ⟨T, t1, t2⟩ := aux_sym_9982.2
  obtain ⟨i0, aux_sym_7635⟩ := aux_sym_204 (Λ := D.aux_sym_5807 M) fun γ u => t2 γ (((aux_sym_6671.L.aux_lem_8125 D M).1 γ).1 u).1
  rw [← Subgroup.inf_relIndex_right] at i0 aux_sym_7635
  have v := aux_sym_10278.J.aux_sym_5190 (D := D) aux_sym_6671.L.aux_lem_8125 M0
  rw [inf_eq_left.2 (le 3 aux_sym_7414)] at v
  have mu := Subgroup.relIndex_mul_relIndex (Γ ⊓ D.aux_sym_5807 M) (D.aux_sym_5807 M) (D.aux_sym_5807 3) inf_le_right (le 3 aux_sym_7414)
  obtain ⟨j, aux_sym_7117⟩ : ∃ j, j = s.factorial * A 1 ((aux_sym_6872 g b).aux_sym_326 2) := ⟨_, rfl⟩
  have ja : A 1 ((aux_sym_6872 g b).aux_sym_326 2) ≤ j := (Nat.le_mul_of_pos_left _ s.factorial_pos).trans aux_sym_7117.ge
  have aux_sym_3336 : 0 < j := (Nat.zero_le _).trans_lt ((AuxNs6211.AuxNs2935.aux_sym_2864 _).trans_le ja)
  have : aux_sym_2733 (aux_sym_6872 g b) s 0 := ⟨hs⟩
  have : aux_sym_2733 (aux_sym_6872 g b) r' 0 := ⟨mG.card.trans hs⟩
  have : aux_sym_2733 (aux_sym_6872 g b) M 0 := ⟨l⟩
  have : aux_sym_2733 (aux_sym_6872 g b) D.n 0 := ⟨l'⟩
  have : aux_sym_2733 (aux_sym_6872 g b) r 2 := ⟨n1⟩
  have : aux_sym_2733 (aux_sym_6872 g b) k 2 := ⟨aux_sym_6544⟩
  have a0 : s.factorial * (aux_sym_6872 g b).aux_sym_326 3 ≤ (aux_sym_6872 g b).aux_sym_326 4 := aux_sym_5 _ _ _
  have : aux_sym_2733 (aux_sym_6872 g b) j 4 := ⟨aux_sym_7117.le.trans ((Nat.mul_le_mul_left _ e0).trans a0)⟩
  have a1 : R * M ^ D.n ^ 2 ≤ (aux_sym_6872 g b).aux_sym_326 3 := aux_sym_5 _ _ _
  obtain ⟨m, m1, u, q, aux_sym_3836, aux_sym_3389⟩ := aux_sym_5928 M0 aux_sym_7414 B wt aux_sym_7230 sh Q (R' := (aux_sym_6872 g b).aux_sym_326 3) (aux_sym_6872 g b).up ⟨inf_le_right.trans (le 3 aux_sym_7414),
    (Nat.mul_pos (Nat.pos_of_ne_zero i0) v.2.1).trans_eq mu, mu.ge.trans ((Nat.mul_le_mul (aux_sym_7635.trans t1) v.2.2).trans a1)⟩
    inf_le_right i0 ((aux_sym_6872 g b).aux_sym_8675 2) (aux_sym_5 _ _ _) n1 aux_sym_6544 ja
  generalize (Γ ⊓ D.aux_sym_5807 M).relIndex (D.aux_sym_5807 M) = N at u q aux_sym_3836 aux_sym_3389 aux_sym_7635
  have : aux_sym_2733 (aux_sym_6872 g b) N 0 := ⟨aux_sym_7635.trans t1⟩
  have a2 : (aux_sym_6872 g b).aux_sym_326 4 * (k * j + 1) ^ D.n ≤ (aux_sym_6872 g b).aux_sym_326 9 := aux_sym_5 _ _ _
  have : aux_sym_2733 (aux_sym_6872 g b) m 9 := ⟨m1.trans ((Nat.mul_le_mul ((aux_sym_6872 g b).aux_decl_289 3).ge (Nat.pow_le_pow_right (Nat.succ_pos _)
    ((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)))).trans a2)⟩
  have a3 : D.n + r + j + N + m ≤ (aux_sym_6872 g b).aux_sym_326 12 := aux_sym_5 _ _ _
  have aux_sym_6438 : r + j + m ≤ (aux_sym_6872 g b).aux_sym_326 15 := aux_sym_5 _ _ _
  have aux_sym_6135 : F ((aux_sym_6872 g b).aux_sym_326 1) ≤ (aux_sym_6872 g b).aux_sym_326 12 := ((aux_sym_6872 g b).aux_decl_289 1).ge.trans (aux_sym_6872 g b).up
  obtain ⟨Φ, u', q', p1, c1, aux_sym_7136, aux_sym_10261⟩ := aux_sym_10448 D M k r θ 𝒯 M0 aux_sym_7414 B wt j N m u _ q _ ((aux_sym_6872 g b).aux_sym_8675 12) a3
    (aux_sym_6445.aux_lem_29947 (Q.gen _ le_rfl M ⟨M0, aux_sym_7414, aux_sym_5 _ _ _⟩) aux_sym_6135) (P.aux_lem_13039 aux_sym_8322 (aux_sym_6872 g b).up) aux_sym_3836 aux_sym_3389
  have aux_sym_1912 : s + k * j ≤ (aux_sym_6872 g b).aux_sym_326 15 := aux_sym_5 _ _ _
  have a7 : r + 1 ≤ (aux_sym_6872 g b).aux_sym_326 15 := aux_sym_5 _ _ _
  obtain ⟨h_step_41925, t, a, l1, ch, aux_sym_4725, d2, aux_sym_5959⟩ := aux_sym_2825 D M k r θ 𝒯 M0 aux_sym_7414 B wt one _ inf_le_right j m (u' · q') r' Θ s _ ζ aux_sym_3336 ⟨_, aux_sym_7117⟩ ((aux_sym_6872 g b).aux_sym_8675 15) aux_sym_1912 aux_sym_10261
    (aux_sym_7136.2.imp fun _ h y u => (norm_le_pi_norm _ q').trans (h y u)) mG
  obtain ⟨n, f, θ', ζ₁, aux_sym_4544, aux_sym_6327⟩ := aux_sym_806 M0 aux_sym_7414 B wt aux_sym_5923 re aux_sym_5355 one (le 1 (one_dvd M)) ((aux_sym_6872 g b).aux_sym_8675 15) a7 (aux_sym_5 _ _ _) aux_sym_9322
  obtain ⟨x, -⟩ := aux_sym_1771 D
  have d1 := P.aux_lem_13039 (g1 D M k r θ 𝒯 M0 aux_sym_7414 B wt j N m u' _ q' Φ _ ((aux_sym_6872 g b).aux_sym_8675 15) aux_sym_6438 aux_sym_9322 (aux_sym_6886 p1 e1) c1 aux_sym_7136) e2
  exact of_complex_card_lem_4 g2 aux_sym_6920 aux_sym_8374 g b d1 ch aux_sym_4725 aux_sym_5959 x (aux_sym_5153 D M k r θ 𝒯 M0 aux_sym_7414 B wt j N m u' _ q' aux_sym_3336 c1 aux_sym_10261 x) (P.aux_lem_13039 d2 e2) (aux_sym_5 _ _ _) (aux_sym_5 _ _ _)
    (l1.trans (aux_sym_6872 g b).up) (aux_lem_2986 mG (aux_sym_5 _ _ _)) f (aux_lem_2986 aux_sym_4544 aux_sym_755) aux_sym_6327
end
theorem aux_sym_105 (aux_sym_1771 : aux_sym_298.auxDef_11976) : auxDef_2594 := fun aux_sym_7230 aux_sym_5923 re aux_sym_5355 sh aux_sym_10448 aux_sym_5153 aux_sym_2825 g1 g2 aux_sym_6920 aux_sym_8374 F ok al n L J M s m sl M0 aux_sym_7414 l Γ aux_sym_9982 r' Θ ζ mG => by
  have g := ok.aux_sym_8744.1.toAuxStruct114
  have b : aux_sym_6058 (s + 65536) := le_add_self
  have o : ∀ i, s ≤ (aux_sym_6872 g b).aux_sym_326 i := fun i => le_self_add.trans ((aux_sym_6872 g b).up (Nat.zero_le i))
  have aux_sym_8008 : ∀ i, aux_sym_270 L ((aux_sym_6872 g b).aux_sym_326 i) := fun i => ⟨sl.1.trans (o i), fun a j k => (sl.2 a j k).trans (Int.ofNat_le.2 (o i))⟩
  obtain ⟨J', aux_sym_7167, aux_sym_4350⟩ := ok.aux_sym_3129 n L _ b (aux_sym_8008 0) J m
  rw [← aux_eq_lem_1778 (aux_eq_lem_2490 L aux_sym_7167)] at mG ⊢
  obtain ⟨aux_sym_2771, aux_sym_4542, back⟩ := aux_sym_192 aux_sym_7167 Θ
  replace mG := (aux_sym_4542 ..).2 mG
  have a0 : (aux_sym_6872 g b).aux_sym_326 40 + 1 ≤ (aux_sym_6872 g b).aux_sym_326 99 := aux_sym_5 _ _ _
  refine ⟨(aux_sym_6872 g b).aux_sym_326 40, a0.trans (G.aux_le_lem_10362 g ok.aux_sym_8744.2 s b), o 40, (aux_sym_6872 g b).aux_sym_8675 40, back _ _ _ ?_⟩
  clear aux_sym_4542 back a0
  replace aux_sym_9982 : AuxNs73 L J' Γ s := by
    unfold AuxNs73 at aux_sym_9982 ⊢
    rwa [aux_eq_lem_16285 (aux_eq_lem_2490 L aux_sym_7167)]
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : AuxStruct54, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ aux_sym_7167⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : aux_sym_2788 D ((aux_sym_6872 g b).aux_sym_326 1) := ⟨(aux_sym_6872 g b).aux_sym_8675 1, aux_sym_8008 1, aux_sym_4350⟩
  have lv : AuxNs34 M ((aux_sym_6872 g b).aux_sym_326 1) := ⟨M0, aux_sym_7414, l.trans (o 1)⟩
  obtain ⟨S, N, aux_sym_6833⟩ := aux_exists_lem_475 ok.aux_sym_5355
  have e2 := (aux_sym_6872 g b).aux_decl_289 1
  have u0 : aux_sym_849 ((aux_sym_6872 g b).aux_sym_326 1) ≤ (aux_sym_6872 g b).aux_sym_326 2 := (ok.aux_sym_8744.1.aux_sym_1305 _).trans e2.ge
  obtain ⟨n1, ⟨k, aux_sym_6544, -, aux_sym_5270, aux_sym_4243, -, full⟩, one, -, -⟩ := N.nm D M _ sd lv
  have : aux_sym_2733 (aux_sym_6872 g b) ((S.C D).r M) 2 := ⟨n1.trans u0⟩
  obtain ⟨α, a1, a2, a3⟩ := G.aux_eq_lem_11999 (D := D) (E := D) (fun i => i) (fun _ _ => rfl) (fun _ u => u) sd.1
  have gp := N.aux_sym_8744 D D α 0 M M _ sd sd lv lv a1 (fun _ => aux_lem_1807 sd.1 (mul_zero (0 : ℝ))) a2
  simp only [a3] at gp
  have aux_sym_8322 : aux_sym_7604 ((aux_sym_6872 g b).aux_sym_326 9) (· ∈ aux_sym_10149 D.X ((S.C D).θ M)) := P.aux_lem_13039 ((((aux_sym_7622.aux_decl_157 (s := aux_sym_6872 g b) (P.aux_lem_13039 gp u0)).comp _
    (fun x => (x, x)) _).aux_decl_314 fun _ x => ⟨fun ⟨y, m, s, s0, e⟩ => ⟨y, m, s, s, s0, s0, Prod.ext e e⟩,
      fun ⟨y, m, s, _, s0, _, e⟩ => ⟨y, m, s, s0, congrArg Prod.fst e⟩⟩).h) ((aux_sym_6872 g b).up (by decide))
  have B := ((S.C D).base M M0 aux_sym_7414).1
  have aux_sym_1524 := fun γ => ((aux_sym_6671.L.aux_lem_8125 D M).1 γ).1
  have le : ∀ a, a ∣ M → D.aux_sym_5807 M ≤ D.aux_sym_5807 a := fun a d γ u =>
    ((aux_sym_6671.L.aux_lem_8125 D a).1 γ).2 ⟨(aux_sym_1524 γ u).1, fun i j => (Int.natCast_dvd_natCast.2 d).trans ((aux_sym_1524 γ u).2 i j)⟩
  have wt : AuxStruct23.aux_sym_7418 D M ((S.C D).θ M) k := ⟨aux_sym_5270, fun j f => ⟨full j f, fun ⟨P, p, e⟩ => ⟨aux_sym_10665.P.aux_sym_9876 (AuxNs5707.aux_lem_1535 aux_sym_4243 p).1 e, fun γ u y v => by
    rw [e y v, e _ ((aux_sym_1524 γ u).1.2.le ⟨y, v, rfl⟩)]
    exact (AuxNs5707.aux_lem_1535 aux_sym_4243 p).2 γ u y v⟩⟩⟩
  exact mid M0 aux_sym_7414 B wt aux_sym_1771 aux_sym_7230 aux_sym_5923 re aux_sym_5355 sh aux_sym_10448 aux_sym_5153 aux_sym_2825 g1 g2 aux_sym_6920 aux_sym_8374 g b one le (al D _ sd).1 ⟨aux_sym_9982.1, aux_sym_9982.2.imp fun _ t => ⟨t.1.trans (o 0), t.2⟩⟩
    (l.trans (o 0)) (aux_sym_8008 0).1 (n1.trans u0) (aux_sym_6544.trans u0) aux_sym_8322 (o 0) mG

end aux_sym_4729.AuxNs6415.AuxNs2935
