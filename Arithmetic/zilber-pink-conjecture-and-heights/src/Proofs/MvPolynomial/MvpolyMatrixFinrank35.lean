import Proofs.MvPolynomial.MvpolyComplexDist
import Proofs.MvPolynomial.MvpolyMatrixFinrankSubset
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq31

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.J
open aux_sym_6671 AuxNs1671.L AuxNs6218 aux_sym_9078.F Matrix Metric MvPolynomial
open aux_sym_9078 (aux_sym_5591 mvpolyComplexDistDef_12)
open aux_sym_2832 (aux_decl_215 AuxNs3229)
open aux_sym_2832.N (aux_sym_4359 aux_lem_14402 aux_lem_7253)
open aux_sym_3620 (AuxNs781)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r} {κ κ' S : Type}
def aux_sym_7489 (d : ℕ) (p : B.P r) : Prop := AuxNs893.auxDef_5027 p.1 ∧ aux_sym_4729.aux_sym_6687 B.D d p.2
theorem aux_sym_7489.aux_sym_208 {d} {p : B.P r} (h : aux_sym_7489 d p) : p ∈ B.X r := ⟨h.1.1, h.2.elim fun _ u => u.2.1⟩
def aux_sym_4159 (Θ : B.P r → κ → ℂ) (𝔲 : aux_sym_2832.Sub r) (Q : S → ℕ → B.P r → Prop) (d C : ℕ) : Prop :=
  ∀ (e : ℕ) (β : Type) (f : β → MvPolynomial κ ℂ), 0 < e → e ≤ d → (∀ i, AuxNs781 Set.univ d (f i)) → ∀ s (k N : ℕ) (F : Finset (B.P r)), 1 ≤ N →
    (∀ p ∈ F, aux_sym_7489 d p ∧ (∀ i, eval (Θ p) (f i) = 0) ∧ aux_sym_5355 (aux_sym_2974 𝔲 p) p = k ∧ Q s N p) → C * (N : ℝ) ^ (1 / (e : ℝ)) < F.card →
    ∃ x : ℂ → B.P r, AuxNs4853 x ∧ x 0 ∈ F ∧ (∀ t ∈ ball (0 : ℂ) 1, ∀ i, eval (Θ (x t)) (f i) = 0) ∧
      ∀ l, aux_sym_5787 l (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ aux_sym_179 l (x 0)) → mvpolyComplexDistDef_12 (1 + aux_sym_5355 (l ⊓ aux_sym_2974 𝔲 (x 0)) (x 0)) fun t => aux_decl_368 (x t)
theorem aux_sym_5381 {N c e : ℕ} {Y : ℝ} (e0 : 0 < e) (aux_sym_6754 : 1 ≤ Y) (h_step_20425 : N ≤ Y) :
    (((N + 2) ^ (c + 1) : ℕ) : ℝ) ^ (1 / (((c + 1) * e : ℕ) : ℝ)) ≤ 3 * Y ^ (1 / (e : ℝ)) := by
  rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_mul (c + 1), one_div, mul_inv,
    mul_inv_cancel_left₀ (by positivity), one_div]
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) (show _ ≤ 3 * Y by push_cast; linarith) (by positivity)).trans ?_
  rw [Real.mul_rpow (by norm_num) (by linarith)]
  exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 e0))).trans_eq (Real.rpow_one _)) (Real.rpow_nonneg (by linarith) _)
variable (a : AuxStruct182) (x₀ : AuxStruct44) (aux_sym_8424 : auxDef_6380) (l1 : finrankDef_40) {Φ : ℕ → ℕ} {𝒮 : aux_sym_10109} {𝒟 : aux_sym_2832.AuxNs462 g r M 𝔲} {d : ℕ}
include a l1
theorem aux_sym_4149 (h : AuxNs5875.auxDef_13299 Φ 𝒮) (lv : AuxNs893.AuxNs34 6 g M) (φ : aux_sym_4940 𝒮 ⟨r, 𝔲, 𝒟, B⟩) (aux_sym_8806 : AuxNs5875.aux_sym_9622 ⟨r, 𝔲, 𝒟, B⟩ d) : aux_sym_4159 (aux_sym_2838 (aux_sym_2832.co M) ((𝒮.C B.D).θ M)) 𝔲
    (fun (_ : Unit) N p => ∃ l, aux_sym_7570 l p ∧ aux_sym_1601 l N ∧ aux_sym_179 l p ⊆ aux_sym_179 (aux_sym_2974 𝔲 p) p) d (Φ d) := fun e β f e0 aux_sym_7311 hf _ k N F n1 hF hc => by
  have aux_sym_4960 : aux_sym_2832.aux_sym_7288.aux_sym_9860 𝔲 := 𝒟.symm
  choose! l aux_sym_8407 aux_sym_6691 aux_sym_5404 using fun p m => (hF p m).2.2.2
  obtain ⟨_, m, p', m', x, u1, rfl, u, aux_sym_8753, aux_sym_10939⟩ := h g M lv _ φ d aux_sym_8806 e β N F l f e0 aux_sym_7311 n1 hf
    (fun p m => ⟨(hF p m).1.1, (hF p m).1.2, aux_sym_8407 p m, aux_sym_6691 p m, (hF p m).2.1⟩) hc
  change ℂ → B.P r at x
  change B.P r at p'
  change x 0 ∈ aux_sym_179 (l p') p' at u
  have L := (l1 g r B).2
  obtain ⟨aux_sym_6544, aux_sym_1186, -⟩ := ((L _ _).2 ((L _ _).1 (aux_sym_8407 p' m')).1).2.2.1 _ u
  refine ⟨x, u1, m, aux_sym_8753, fun k v w => aux_lem_20438 (aux_sym_10939 k v w) (Nat.add_le_add_left ?_ 1)⟩
  obtain ⟨⟨v1, v2⟩, v3, aux_sym_5719⟩ := And.intro (aux_sym_8084 a v aux_sym_6544) (aux_sym_8084 a v ((L _ _).1 ((l1 g r B).1 𝔲 aux_sym_4960 _ (hF _ m).1.aux_sym_208).1).1)
  refine aux_le_lem_5516 l1 v1 v3 ?_
  rw [v2, aux_sym_5719, aux_sym_1186, ← aux_sym_1626 a l1 aux_sym_4960 (hF _ m').1.aux_sym_208 (aux_sym_5404 p' m' u) ((hF _ m').2.2.1.trans (hF _ m).2.2.1.symm).le]
  exact Set.inter_subset_inter_right _ (aux_sym_5404 p' m')
theorem aux_sym_7057 (y₀ : AuxStruct119) (two : aux_sym_7009) (h : AuxNs5875.mvpolyComplexDistDef_9 Φ 𝒮) (lv : AuxNs893.AuxNs34 6 g M) (φ : aux_sym_4940 𝒮 ⟨r, 𝔲, 𝒟, B⟩) (aux_sym_8806 : AuxNs5875.aux_sym_9622 ⟨r, 𝔲, 𝒟, B⟩ d)
    {B₂ : AuxNs6218 (g + g)} {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n} (q : aux_sym_2902.auxDef_688 e) (aux_sym_6198 : AuxNs5875.aux_sym_8460 B₂ d) : aux_sym_4159 (aux_sym_2838 (aux_sym_2832.co M) ((𝒮.C B.D).θ M)) 𝔲
      (fun s : {s : B.P r // aux_sym_7489 d s} => auxDef_1691 e 𝔲 s.1) d (Φ d) := fun n β f e0 aux_sym_7311 hf ⟨s, hs⟩ _ N F aux_sym_10678 hF hc => by
  have aux_sym_4960 : aux_sym_2832.aux_sym_7288.aux_sym_9860 𝔲 := 𝒟.symm
  obtain ⟨E₂, e₂, q₂⟩ := y₀.pd B.E B.E
  obtain ⟨aux_sym_8248, -⟩ := two g r B B B₂ e E₂ e₂ q q₂
  choose! l aux_sym_8407 aux_sym_6691 aux_sym_5404 using fun p m => (hF p m).2.2.2
  obtain ⟨_, m, p', m', x, x1, rfl, u, aux_sym_9368, aux_sym_10939⟩ := h g M lv _ φ d aux_sym_8806 B₂ e s q aux_sym_6198 hs.1 hs.2 n β N F l f e0 aux_sym_7311 aux_sym_10678 hf
    (fun p m => ⟨(hF p m).1.1, (hF p m).1.2, aux_sym_8407 p m, aux_sym_6691 p m, (hF p m).2.1⟩) hc
  change ℂ → B.P r at x
  change B.P r at p'
  change aux_sym_4775 e s (x 0) ∈ aux_sym_179 (l p') (aux_sym_4775 e s p') at u
  refine ⟨x, x1, m, aux_sym_9368, fun k v w => ?_⟩
  have L := (l1 _ (r + r) B₂).2
  have ad := (((L _ _).1 (aux_sym_8407 p' m')).2 _).1 u
  obtain ⟨aux_sym_6544, aux_sym_1186⟩ := (L _ _).1 ad
  obtain ⟨v3, aux_sym_5719⟩ := aux_sym_8084 a v (((l1 g r B).2 _ _).1 ((l1 g r B).1 𝔲 aux_sym_4960 _ (hF _ m).1.aux_sym_208).1).1
  obtain ⟨⟨k₂, aux_sym_5336, aux_sym_5555, -⟩, k₃, aux_sym_3657, aux_sym_9236, aux_sym_4183⟩ := And.intro (aux_sym_8248 s hs.aux_sym_208 k _ v) (aux_sym_8248 s hs.aux_sym_208 _ _ v3)
  obtain ⟨v1, v2⟩ := aux_sym_8084 a aux_sym_5336 aux_sym_6544
  refine aux_lem_20438 (aux_sym_10939 k₂ aux_sym_5336 fun t o => aux_sym_5555.ge ⟨_, w t o, rfl⟩) (Nat.add_le_add_left ((aux_le_lem_5516 l1 v1 aux_sym_3657 ?_).trans aux_sym_4183.le) 1)
  rw [v2, aux_sym_5555, aux_sym_9236, aux_sym_5719, ← aux_sym_1626 a l1 aux_sym_4960 (hF _ m').1.aux_sym_208 (aux_sym_5404 p' m' _ (hF _ m).1.aux_sym_208 ad) ((hF _ m').2.2.1.trans (hF _ m).2.2.1.symm).le]
  rintro _ ⟨⟨o, aux_sym_9003, rfl⟩, aux_sym_6212⟩
  exact ⟨o, ⟨aux_sym_9003, aux_sym_5404 p' m' o ((((l1 g r B).2 _ _).2 v).2.1 aux_sym_9003) ((aux_sym_1186 _).1 aux_sym_6212)⟩, rfl⟩
include x₀ aux_sym_8424
theorem aux_lem_4255 (h3 : 3 ∣ M) {c₀ 𝒯} (hg : aux_sym_2832.aux_sym_8606 g M c₀ 𝒯) (D : aux_sym_2832.AuxNs462 g r M 𝔲) (M0 : 0 < M) {η : B.P r → κ → ℂ} {Θ : B.P r → κ' → ℂ}
    (aux_sym_1403 : ∀ x ∈ B.X r, ∀ z ∈ B.X r, aux_sym_5591 (Θ x) (Θ z) ↔ z ∈ aux_sym_1032 M (aux_sym_179 (aux_decl_215 g 𝔲, ⊥) x))
    (aux_sym_4711 : ∀ p ∈ B.X r, dim (B.X r) (aux_sym_4243 Θ) (aux_sym_251 M 𝔲 p) + Module.finrank ℚ 𝔲 = aux_sym_5355 (aux_sym_2974 𝔲 p) p)
    (co : ∀ γ, AuxNs3229 γ → ∀ δ ∈ B.D.aux_sym_5807 3, AuxNs504 (B.X r) (aux_sym_4243 Θ) fun x z => x ∈ B.X r ∧ z = aux_sym_192 γ δ x)
    (ju : ∀ V (Z : aux_sym_2832.aux_sym_4509 g r M 𝔲) (x : ℂ → B.P r), aux_sym_223 (B.X r) (aux_sym_4243 Θ) V → AuxNs4853 x → (x 0).1 ∈ Z.AuxStruct4 →
      (∀ t ∈ ball (0 : ℂ) 1, x t ∈ V ∧ (x t).1 ∈ Z.Z) → (∀ l, aux_sym_5787 l (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ aux_sym_179 l (x 0)) →
        mvpolyComplexDistDef_12 (1 + aux_sym_5355 (l ⊓ aux_sym_2974 𝔲 (x 0)) (x 0)) fun t => aux_decl_368 (x t)) → AuxNs156 (B.X r) Θ (aux_sym_251 M 𝔲) V (x 0))
    (red : ∀ z ∈ B.X r, ∃ γ, AuxNs3229 γ ∧ ∃ δ ∈ B.D.aux_sym_5807 3, aux_sym_7489 d (aux_sym_192 γ δ z)) {Γ : Finset (aux_sym_9078.aux_sym_5458 (g + r))}
    (hΓ : ∀ γ, AuxNs3229 γ → ∃ γ' ∈ Γ, AuxNs3229 γ' ∧ γ'⁻¹ * γ ∈ aux_sym_2832.aux_sym_5353 g r M) {T : Finset (aux_sym_5527 B.D.n)}
    (t2 : ∀ δ ∈ B.D.aux_sym_5807 3, ∃ δ' ∈ T, δ' ∈ B.D.aux_sym_5807 3 ∧ δ'⁻¹ * δ ∈ B.D.aux_sym_5807 M) {C ω : ℕ}
    (nu : Γ.card * T.card * Fintype.card (aux_sym_2832.aux_sym_6554 r → aux_sym_9078.aux_sym_6119 g M) * C * 3 ≤ ω) {V} (hV : aux_sym_223 (B.X r) (aux_sym_4243 Θ) V)
    (aux_sym_6602 : ∀ γ, AuxNs3229 γ → ∀ δ ∈ B.D.aux_sym_5807 3, ∀ Z : aux_sym_2832.aux_sym_4509 g r M 𝔲, (∀ i, (Z.β' i).degree = 4 * M) → ∃ (β : Type) (f : β → MvPolynomial κ ℂ),
      (∀ k, AuxNs781 Set.univ d (f k)) ∧ ∀ z ∈ B.X r, (∀ k, eval (η z) (f k) = 0) ↔ z ∈ aux_sym_192 γ δ '' V ∧ z.1 ∈ Z.Z)
    {Q : S → ℕ → B.P r → Prop} (hC : aux_sym_4159 η 𝔲 Q d C) (e : ℕ) {n : ℕ} (n0 : 0 < n) (nd : (e + 1) * n ≤ d) (s) (k N : ℕ) (Y : ℝ)
    (F : Finset (B.P r)) (aux_sym_6754 : 1 ≤ Y) (h_step_20425 : N ≤ Y) (h1 : ∀ p ∈ F, p ∈ V ∧ dim (B.X r) (aux_sym_4243 Θ) (aux_sym_251 M 𝔲 p) = k ∧
      ∀ z ∈ aux_sym_179 (aux_decl_215 g 𝔲, ⊥) p, ∀ γ, AuxNs3229 γ → ∀ δ ∈ B.D.aux_sym_5807 3, Q s ((N + 2) ^ (e + 1)) (aux_sym_192 γ δ z))
    (h2 : ∀ p ∈ F, ∀ q ∈ F, aux_sym_5591 (Θ p) (Θ q) → p = q) (h4 : ω * Y ^ (1 / (n : ℝ)) < F.card) : ∃ p ∈ F, AuxNs156 (B.X r) Θ (aux_sym_251 M 𝔲) V p := by
  classical
  have aux_sym_9404 := a.b.aux_sym_9596 g r M c₀ 𝒯 hg
  have tr : ∀ γ, AuxNs3229 γ → ∀ δ ∈ B.D.aux_sym_5807 3, ∀ W, aux_sym_223 (B.X r) (aux_sym_4243 Θ) W → aux_sym_223 (B.X r) (aux_sym_4243 Θ) (aux_sym_192 γ δ '' W) ∧
      (auxDef_14139 (B.X r) (aux_sym_4243 Θ) W → auxDef_14139 (B.X r) (aux_sym_4243 Θ) (aux_sym_192 γ δ '' W)) ∧
        dim (B.X r) (aux_sym_4243 Θ) (aux_sym_192 γ δ '' W) = dim (B.X r) (aux_sym_4243 Θ) W := fun γ i δ d W hW => by
    obtain ⟨a1, -, -, a2, a3⟩ := (a.G.f.aux_sym_1742 _ _ _ _ (co γ i δ d)).2 W hW
    rw [show aux_sym_4418 (fun x z => x ∈ B.X r ∧ z = aux_sym_192 γ δ x) W = aux_sym_192 γ δ '' W from Set.ext fun T' => exists_congr
      fun T => and_congr_right fun h => (and_iff_right (aux_sym_4359 hW h)).trans eq_comm] at a1 a2 a3
    exact ⟨a1, a2, congrArg sSup a3⟩
  have mm := fun γ i δ d x h => aux_eq_lem_825 (γ := γ) (δ := δ) (x := x) (B := B) aux_sym_8424 l1 D.symm i d h
  have s2 := (a.b.fld_1274 g r M c₀ 𝒯 hg 𝔲 D).2
  choose Z₀ aux_sym_2778 y2 using aux_sym_2832.C.aux_ne_zero_lem_415 (g := g) (M := M) D.symm
  choose Z h_step_28263 aux_sym_5944 using fun (γ : Γ.filter AuxNs3229) (o : aux_sym_2832.aux_sym_6554 r → aux_sym_9078.aux_sym_6119 g M) => aux_sym_2832.aux_sym_3964.eq_of_finset_lem_46 a.G a.l (aux_sym_2832.aux_sym_3964.aux_decl_285 a.G a.l a.b) M0
    (dvd_trans ⟨2, rfl⟩ hg.aux_sym_5190.2.1) aux_sym_9404 (Z₀ o) (Finset.mem_filter.1 γ.2).2
  obtain ⟨⟨⟨γ₀, δ₀⟩, h_step_41578⟩, F', u1, aux_sym_8753, aux_sym_10939⟩ := aux_sym_2832.N.aux_sym_6291 (β := (Γ.filter AuxNs3229 × T.filter (· ∈ B.D.aux_sym_5807 3)) × (aux_sym_2832.aux_sym_6554 r → aux_sym_9078.aux_sym_6119 g M))
    (y := (((N + 2) ^ (e + 1) : ℕ) : ℝ) ^ (1 / (((e + 1) * n : ℕ) : ℝ))) (fun _ => (C : ℝ)) (fun i p => ∃ q ∈ B.X r,
      aux_sym_5591 (Θ p) (Θ q) ∧ aux_sym_5355 (aux_sym_2974 𝔲 q) q = aux_sym_5355 (aux_sym_2974 𝔲 p) p ∧ (aux_sym_192 i.1.1.1 i.1.2.1 q).1 ∈ (Z i.1.1 i.2).AuxStruct4 ∩ (Z i.1.1 i.2).Z ∧
        aux_sym_7489 d (aux_sym_192 i.1.1.1 i.1.2.1 q) ∧ Q s ((N + 2) ^ (e + 1)) (aux_sym_192 i.1.1.1 i.1.2.1 q)) (fun p hp => by
    obtain ⟨a1, -, a3⟩ := h1 p hp
    have m := aux_sym_4359 hV a1
    choose o ho using (aux_sym_9404.off _ m.1).2
    obtain ⟨aux_sym_5404, -, -, _, -, aux_sym_9087⟩ := s2 _ _ (y2 o _ m.1 ho)
    obtain ⟨z, aux_sym_7014, aux_sym_619⟩ : ∃ z ∈ aux_sym_179 (aux_decl_215 g 𝔲, ⊥) p, z.1 ∈ (Z₀ o).Z := ⟨(_, p.2), ⟨(((a.l.fld_1691 g r).2.2 _ m.1).2.2.2.2.2 𝔲 D.symm).2.2.2.ge
      ⟨_, (aux_sym_9087.self_of_nhdsWithin m.1).1, rfl⟩, Set.mem_of_eq_of_mem (congrArg (fun τ => aux_sym_2902.aux_sym_297 B.e (B.π τ) p.2)
        (by ext i j; simp [aux_sym_2832.aux_sym_358, aux_sym_2832.aux_sym_161])) (aux_sym_122.aux_mem_lem_1481 (aux_lem_4089 m))⟩, (aux_sym_9087.self_of_nhdsWithin m.1).2⟩
    obtain ⟨aux_sym_2634, -, aux_sym_6603⟩ := aux_lem_13670 a l1 D.symm m aux_sym_7014
    obtain ⟨γ, g1, δ, g2, aux_sym_8244⟩ := red z aux_sym_2634
    obtain ⟨⟨γ', aux_sym_10718, aux_sym_1654, aux_sym_4651⟩, δ', aux_sym_421, aux_sym_9160, aux_sym_712⟩ := And.intro (hΓ γ g1) (t2 δ g2)
    obtain ⟨aux_sym_1323, -, aux_sym_1492⟩ := mm _ (aux_sym_2832.aux_sym_9218 a.l aux_sym_4651) _ (aux_sym_10111 x₀.lv _ h3 aux_sym_712) z aux_sym_2634
    have aux_sym_4257 := aux_sym_5944 ⟨γ', Finset.mem_filter.2 ⟨aux_sym_10718, aux_sym_1654⟩⟩ o _ aux_sym_4651 _ ⟨aux_sym_5404 aux_sym_7014.1, aux_sym_619⟩
    refine ⟨((⟨γ', Finset.mem_filter.2 ⟨aux_sym_10718, aux_sym_1654⟩⟩, ⟨δ', Finset.mem_filter.2 ⟨aux_sym_421, aux_sym_9160⟩⟩), o), _, aux_sym_1323, (aux_sym_1403 p m _ aux_sym_1323).2 ⟨_, aux_sym_4651, _, aux_sym_712, z, aux_sym_7014, rfl⟩, aux_sym_1492.trans aux_sym_6603, ?_⟩
    rw [← aux_lem_29333 a (aux_sym_2832.aux_sym_9218 a.l aux_sym_4651) aux_sym_1654 _ _ aux_sym_2634]
    refine ⟨aux_sym_4257, ?_⟩
    rw [mul_inv_cancel_left, mul_inv_cancel_left]
    exact ⟨aux_sym_8244, a3 z aux_sym_7014 γ g1 δ g2⟩) (lt_of_le_of_lt (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.cast_mul]
      refine (mul_le_mul_of_nonneg_left (aux_sym_5381 n0 aux_sym_6754 h_step_20425) (Nat.cast_nonneg _)).trans ?_
      rw [← mul_assoc, show (3 : ℝ) = (3 : ℕ) by norm_num, ← Nat.cast_mul, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Nat.mul_le_mul_right 3 (Nat.mul_le_mul_right C (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Finset.card_filter_le _ _) (Finset.card_filter_le _ _))))).trans nu)) (Real.rpow_nonneg (by linarith) _)) h4)
  choose! q aux_sym_1323 aux_sym_1492 aux_sym_4257 aux_sym_9620 aux_sym_4065 aux_sym_3922 using aux_sym_8753
  obtain ⟨aux_sym_7635, aux_sym_4725⟩ := And.intro (Finset.mem_filter.1 γ₀.2).2 (Finset.mem_filter.1 δ₀.2).2
  have aux_sym_2167 := fun p m => h1 p (u1 m)
  obtain ⟨β, f, f1, f2⟩ := aux_sym_6602 _ aux_sym_7635 _ aux_sym_4725 (Z γ₀ h_step_41578) fun i => (h_step_28263 _ _ i).trans (by rw [aux_sym_2778, mul_one])
  obtain ⟨x, v1, v2, v3, aux_sym_5719⟩ := hC _ β f (Nat.mul_pos e.succ_pos n0) nd f1 s (k + Module.finrank ℚ 𝔲) _
    (F'.image fun p => aux_sym_192 γ₀.1 δ₀.1 (q p)) (Nat.one_le_pow _ _ (by omega)) (Finset.forall_mem_image.2 fun p m => ⟨aux_sym_4065 p m,
      (f2 _ (aux_sym_4065 p m).aux_sym_208).2 ⟨⟨_, aux_lem_14402 hV (aux_sym_2167 p m).1 (aux_sym_1323 p m) (aux_sym_1492 p m), rfl⟩, (aux_sym_9620 p m).2⟩,
      by rw [(mm _ aux_sym_7635 _ aux_sym_4725 _ (aux_sym_1323 p m)).2.2, aux_sym_4257 p m, ← aux_sym_4711 p (aux_sym_4359 hV (aux_sym_2167 p m).1), (aux_sym_2167 p m).2.1], aux_sym_3922 p m⟩) (by
      rwa [Finset.card_image_of_injOn fun p hp p' hp' e => h2 p (u1 hp) p' (u1 hp') (by
        obtain ⟨b, aux_sym_3389, aux_sym_8407⟩ := aux_sym_1492 p hp
        obtain ⟨b', aux_sym_6691, aux_sym_5404⟩ := aux_lem_7253 (aux_sym_1492 p' hp')
        rw [← aux_lem_25809 a aux_sym_7635 δ₀.1 (aux_sym_1323 p' hp'), ← show _ = aux_sym_192 _ _ (q p') from e, aux_lem_25809 a aux_sym_7635 _ (aux_sym_1323 p hp), aux_sym_8407, smul_smul] at aux_sym_5404
        exact ⟨_, mul_ne_zero aux_sym_6691 aux_sym_3389, aux_sym_5404⟩)])
  obtain ⟨p, m, e0⟩ := Finset.mem_image.1 v2
  have c1 := (tr _ aux_sym_7635 _ aux_sym_4725 V hV).1
  obtain ⟨W, aux_sym_3055, aux_sym_2416, aux_sym_9490, aux_sym_4648, h_step_39768⟩ := ju _ (Z γ₀ h_step_41578) x c1 v1 (e0 ▸ (aux_sym_9620 p m).1) (fun t o => (f2 _ (aux_mem_lem_668 v1 t o)).1 (v3 t o)) aux_sym_5719
  obtain ⟨-, aux_sym_8407, aux_sym_6691⟩ := tr _ (aux_sym_2832.aux_lem_7420 a.l aux_sym_7635) _ (inv_mem aux_sym_4725) W aux_sym_3055.1
  have pm := aux_sym_4359 hV (aux_sym_2167 p m).1
  refine ⟨p, u1 m, _, aux_sym_8407 aux_sym_3055, aux_lem_14402 (aux_sym_8407 aux_sym_3055).1 ⟨_, aux_sym_2416, e0 ▸ aux_lem_25809 a aux_sym_7635 _ (aux_sym_1323 p m)⟩ pm (aux_lem_7253 (aux_sym_1492 p m)),
    Set.image_subset_iff.2 fun z o => (aux_sym_9490 o).elim fun z' h => ?_, aux_sym_4648.trans aux_sym_6691.ge, Set.forall_mem_image.2 fun z o => ?_⟩
  · rw [Set.mem_preimage, ← h.2, aux_lem_25809 a aux_sym_7635 _ (aux_sym_4359 hV h.1)]
    exact h.1
  · obtain ⟨aux_sym_5404, -, aux_sym_9087⟩ := mm _ (aux_sym_2832.aux_lem_7420 a.l aux_sym_7635) _ (inv_mem aux_sym_4725) z (aux_sym_4359 aux_sym_3055.1 o)
    have aux_sym_7089 := (mm _ aux_sym_7635 _ aux_sym_4725 _ (aux_sym_1323 p m)).2.2
    rw [e0] at aux_sym_7089
    have := And.intro (And.intro (aux_sym_4711 _ aux_sym_5404) (aux_sym_4711 z (aux_sym_4359 aux_sym_3055.1 o))) (And.intro (And.intro (aux_sym_4711 p pm) (aux_sym_4711 _ (aux_sym_4359 aux_sym_3055.1 aux_sym_2416)))
      (And.intro (h_step_39768 z o) (aux_sym_4257 p m)))
    omega
end AuxNs1671.J
