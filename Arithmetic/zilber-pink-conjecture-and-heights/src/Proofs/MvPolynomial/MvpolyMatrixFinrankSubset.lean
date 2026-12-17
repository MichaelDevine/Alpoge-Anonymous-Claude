import Proofs.MvPolynomial.MvpolyMatrixComplex69

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.J
open aux_sym_6671 AuxNs1671.L AuxNs6218 aux_sym_9078.F Matrix Metric MvPolynomial
open aux_sym_9078 (aux_sym_5591 mvpolyComplexDistDef_12)
open aux_sym_2832 (aux_decl_215 AuxNs3229 AuxNs1460.mono AuxNs1460.aux_decl_400 aux_lem_5346)
open aux_sym_2832.N (aux_sym_4359 aux_lem_14402 aux_lem_7253 aux_eq_lem_481)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r} {κ κ' S : Type} (a : AuxStruct182) (x₀ : AuxStruct44) (aux_sym_8424 : auxDef_6380) (l1 : finrankDef_40) (h3 : 3 ∣ M)
include a x₀ aux_sym_8424 l1 h3

theorem aux_sym_347 (aux_sym_1247 : convexMvpolyDetDef) (aux_sym_2187 : complexEventuallyNhdsDef_6) (aux_sym_4960 : aux_sym_2832.aux_sym_7288.aux_sym_9860 𝔲) {l : B.L r} {z : B.P r} (n : aux_sym_5787 l z) (s : aux_sym_179 l z ⊆ aux_sym_251 M 𝔲 z) :
    aux_sym_179 l z ⊆ aux_sym_179 (aux_sym_2974 𝔲 z) z := by
  obtain ⟨⟨Ω, Φ, c1, c2, aux_sym_10146, -, aux_sym_10046, aux_sym_4544, -⟩, -⟩ := aux_sym_1247 g r B l z n
  obtain ⟨n1, aux_sym_6544, -⟩ := ((l1 g r B).2 _ _).2 n
  have := aux_lem_1816 (B := B) (r := r)
  have t := fun (γ : aux_sym_9078.aux_sym_5458 (g + r) × aux_sym_5527 B.D.n) (h : AuxNs3229 γ.1 ∧ γ.2 ∈ B.D.aux_sym_5807 3) => aux_eq_lem_825 aux_sym_8424 l1 aux_sym_4960 h.1 h.2 (aux_sym_6544 n1)
  obtain ⟨_, ⟨γ, u, rfl⟩, v⟩ := aux_sym_2187 g r B _ Ω Φ ((fun γ : aux_sym_9078.aux_sym_5458 (g + r) × aux_sym_5527 B.D.n => aux_sym_192 γ.1 γ.2 '' aux_sym_179 (aux_sym_2974 𝔲 z) z) ''
    {γ | AuxNs3229 γ.1 ∧ γ.2 ∈ B.D.aux_sym_5807 3}) c1 (c2.isConnected ⟨0, aux_sym_10146⟩) aux_sym_4544 (aux_sym_10046.le.trans aux_sym_6544) ((Set.to_countable _).image _)
    (Set.forall_mem_image.2 fun γ u => ⟨_, _, (((l1 g r B).2 _ _).1 ((l1 g r B).1 𝔲 aux_sym_4960 _ (t γ u).1).1).1, (t γ u).2.1⟩)
    ⟨0, aux_sym_10146, Filter.eventually_of_mem (c1.mem_nhds aux_sym_10146) fun w m => let ⟨γ, u, δ, v, p, o, e⟩ := s (aux_sym_10046.le ⟨w, m, rfl⟩)
      ⟨_, ⟨(γ, δ), ⟨aux_sym_2832.aux_sym_9218 a.l u, aux_sym_10111 x₀.lv _ h3 v⟩, rfl⟩, p, o, e.symm⟩⟩
  replace v := (aux_sym_10046.ge.trans v).trans (t γ u).2.1.le
  exact v.trans (aux_sym_1626 a l1 aux_sym_4960 (t γ u).1 (v n1) (t γ u).2.2.le).le

theorem top [Fintype κ] {c₀ 𝒯} (hg : aux_sym_2832.aux_sym_8606 g M c₀ 𝒯) (D : aux_sym_2832.AuxNs462 g r M 𝔲) {θ : aux_sym_3583 B.D.n ℝ → κ → ℂ} (n0 : ∀ y ∈ B.D.X, θ y ≠ 0)
    (M0 : 0 < M) {Θ : B.P r → κ' → ℂ} (aux_sym_1403 : ∀ x ∈ B.X r, ∀ z ∈ B.X r, aux_sym_5591 (Θ x) (Θ z) ↔ z ∈ aux_sym_1032 M (aux_sym_179 (aux_decl_215 g 𝔲, ⊥) x))
    (aux_sym_4711 : ∀ p ∈ B.X r, dim (B.X r) (aux_sym_4243 Θ) (aux_sym_251 M 𝔲 p) + Module.finrank ℚ 𝔲 = aux_sym_5355 (aux_sym_2974 𝔲 p) p)
    (cl : ∀ W, aux_sym_223 (B.X r) (aux_sym_4243 Θ) W → aux_sym_223 (B.X r) (aux_sym_4243 (aux_sym_2838 (aux_sym_2832.co M) θ)) W)
    (co : ∀ γ, AuxNs3229 γ → ∀ δ ∈ B.D.aux_sym_5807 3, AuxNs504 (B.X r) (aux_sym_4243 Θ) fun x z => x ∈ B.X r ∧ z = aux_sym_192 γ δ x)
    (ju : ∀ V (Z : aux_sym_2832.aux_sym_4509 g r M 𝔲) (x : ℂ → B.P r), aux_sym_223 (B.X r) (aux_sym_4243 Θ) V → AuxNs4853 x → (x 0).1 ∈ Z.AuxStruct4 →
      (∀ t ∈ ball (0 : ℂ) 1, x t ∈ V ∧ (x t).1 ∈ Z.Z) → (∀ l, aux_sym_5787 l (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ aux_sym_179 l (x 0)) →
        mvpolyComplexDistDef_12 (1 + aux_sym_5355 (l ⊓ aux_sym_2974 𝔲 (x 0)) (x 0)) fun t => aux_decl_368 (x t)) → AuxNs156 (B.X r) Θ (aux_sym_251 M 𝔲) V (x 0))
    {PP c} (red : ∀ z ∈ B.X r, ∃ γ, AuxNs3229 γ ∧ ∃ δ ∈ B.D.aux_sym_5807 3, aux_sym_6687 PP c (aux_sym_192 γ δ z)) {Q : S → ℕ → B.P r → Prop}
    (hC : aux_sym_2031 (aux_sym_2838 (aux_sym_2832.co M) θ) 𝔲 PP c Q) (e : ℕ) {V} (hV : aux_sym_223 (B.X r) (aux_sym_4243 Θ) V) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ s (k N : ℕ) (Y : ℝ) (F : Finset (B.P r)), 1 ≤ Y → N ≤ Y → (∀ p ∈ F, p ∈ V ∧ dim (B.X r) (aux_sym_4243 Θ) (aux_sym_251 M 𝔲 p) = k ∧
      ∀ z ∈ aux_sym_179 (aux_decl_215 g 𝔲, ⊥) p, ∀ γ, AuxNs3229 γ → ∀ δ ∈ B.D.aux_sym_5807 3, Q s ((N + 2) ^ (e + 1)) (aux_sym_192 γ δ z)) →
      (∀ p ∈ F, ∀ q ∈ F, aux_sym_5591 (Θ p) (Θ q) → p = q) → C * Y ^ ε < F.card → ∃ p ∈ F, AuxNs156 (B.X r) Θ (aux_sym_251 M 𝔲) V p := by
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
  obtain ⟨Γ, hΓ⟩ := aux_sym_9404.fin
  obtain ⟨T, t1, t2⟩ := aux_lem_184 (aux_sym_10111 x₀.lv B.D (one_dvd 3)) ((x₀.idx B.D).1 M M0).2
  obtain ⟨⟨𝒮, s0, s1⟩, s2⟩ := a.b.fld_1274 g r M c₀ 𝒯 hg 𝔲 D
  let J := {i : (aux_sym_9078.aux_sym_5458 (g + r) × aux_sym_5527 B.D.n) × aux_sym_2832.aux_sym_4509 g r M 𝔲 | i ∈ ((Γ : Set _) ×ˢ T) ×ˢ 𝒮 ∧ AuxNs3229 i.1.1 ∧ i.1.2 ∈ B.D.aux_sym_5807 3}
  have : Fintype J := (((Γ.finite_toSet.prod t1).prod s0).subset fun _ h => h.1).fintype
  choose Z aux_sym_5944 using fun i : J => aux_sym_2832.N.mem_of_finset_lem_73 a.G a.l aux_sym_9404 i.1.2 i.2.2.1
  choose f f1 f2 using fun i : J => aux_sym_2832.N.aux_sym_5051 (aux_sym_2838 (aux_sym_2832.co M) θ) {z ∈ aux_sym_192 i.1.1.1 i.1.1.2 '' V | z.1 ∈ (Z i).Z}
  choose C hC using fun i : J => hC (f i) (ε / (e + 1 : ℕ)) (fun P m => (f1 i P m).1) (by positivity)
  refine ⟨|∑ i, C i| * 3 ^ ε, fun s k N Y F aux_sym_6754 h_step_20425 h1 h2 h4 => ?_⟩
  obtain ⟨i, F', u1, aux_sym_8753, aux_sym_10939⟩ := aux_sym_2832.N.aux_sym_6291 (y := (((N + 2) ^ (e + 1) : ℕ) : ℝ) ^ (ε / (e + 1 : ℕ))) C (fun i p => ∃ q ∈ B.X r,
      aux_sym_5591 (Θ p) (Θ q) ∧ aux_sym_5355 (aux_sym_2974 𝔲 q) q = aux_sym_5355 (aux_sym_2974 𝔲 p) p ∧ (aux_sym_192 i.1.1.1 i.1.1.2 q).1 ∈ (Z i).AuxStruct4 ∩ (Z i).Z ∧
        aux_sym_6687 PP c (aux_sym_192 i.1.1.1 i.1.1.2 q) ∧ Q s ((N + 2) ^ (e + 1)) (aux_sym_192 i.1.1.1 i.1.1.2 q)) (fun p hp => by
    obtain ⟨a1, -, a3⟩ := h1 p hp
    have m := aux_sym_4359 hV a1
    obtain ⟨W, aux_sym_8407, aux_sym_6691⟩ := s1 _ m.1
    obtain ⟨aux_sym_5404, -, -, _, -, aux_sym_9087⟩ := s2 W _ aux_sym_6691
    obtain ⟨z, aux_sym_7014, aux_sym_619⟩ : ∃ z ∈ aux_sym_179 (aux_decl_215 g 𝔲, ⊥) p, z.1 ∈ W.Z := ⟨(_, p.2), ⟨(((a.l.fld_1691 g r).2.2 _ m.1).2.2.2.2.2 𝔲 D.symm).2.2.2.ge
      ⟨_, (aux_sym_9087.self_of_nhdsWithin m.1).1, rfl⟩, Set.mem_of_eq_of_mem (congrArg (fun τ => aux_sym_2902.aux_sym_297 B.e (B.π τ) p.2)
        (by ext i j; simp [aux_sym_2832.aux_sym_358, aux_sym_2832.aux_sym_161])) (aux_sym_122.aux_mem_lem_1481 (aux_lem_4089 m))⟩, (aux_sym_9087.self_of_nhdsWithin m.1).2⟩
    obtain ⟨aux_sym_2634, -, aux_sym_6603⟩ := aux_lem_13670 a l1 D.symm m aux_sym_7014
    obtain ⟨γ, g1, δ, g2, aux_sym_8244⟩ := red z aux_sym_2634
    obtain ⟨⟨γ', aux_sym_10718, aux_sym_1654, aux_sym_4651⟩, δ', aux_sym_421, aux_sym_9160, aux_sym_712⟩ := And.intro (hΓ γ g1).2 (t2 δ g2)
    obtain ⟨aux_sym_1323, -, aux_sym_1492⟩ := mm _ (aux_sym_2832.aux_sym_9218 a.l aux_sym_4651) _ (aux_sym_10111 x₀.lv _ h3 aux_sym_712) z aux_sym_2634
    have aux_sym_4257 := aux_sym_5944 ⟨((γ', δ'), W), ⟨⟨aux_sym_10718, aux_sym_421⟩, aux_sym_8407⟩, aux_sym_1654, aux_sym_9160⟩ _ aux_sym_4651 _ ⟨aux_sym_5404 aux_sym_7014.1, aux_sym_619⟩
    refine ⟨⟨((γ', δ'), W), ⟨⟨aux_sym_10718, aux_sym_421⟩, aux_sym_8407⟩, aux_sym_1654, aux_sym_9160⟩, _, aux_sym_1323, (aux_sym_1403 p m _ aux_sym_1323).2 ⟨_, aux_sym_4651, _, aux_sym_712, z, aux_sym_7014, rfl⟩, aux_sym_1492.trans aux_sym_6603, ?_⟩
    rw [← aux_lem_29333 a (aux_sym_2832.aux_sym_9218 a.l aux_sym_4651) aux_sym_1654 _ _ aux_sym_2634]
    refine ⟨aux_sym_4257, ?_⟩
    rw [mul_inv_cancel_left, mul_inv_cancel_left]
    exact ⟨aux_sym_8244, a3 z aux_sym_7014 γ g1 δ g2⟩) (lt_of_le_of_lt (by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_div_cancel₀ _ (by positivity), mul_assoc,
        ← Real.mul_rpow (by positivity) (by linarith)]
      exact mul_le_mul (le_abs_self _) (Real.rpow_le_rpow (by positivity) (by push_cast; linarith) hε.le) (by positivity)
        (abs_nonneg _)) h4)
  choose! q aux_sym_1323 aux_sym_1492 aux_sym_4257 aux_sym_9620 aux_sym_4065 aux_sym_3922 using aux_sym_8753
  obtain ⟨aux_sym_7635, aux_sym_4725⟩ := i.2.2
  have aux_sym_2167 := fun p m => h1 p (u1 m)
  obtain ⟨x, v1, v2, v3, aux_sym_5719⟩ := hC i s (k + Module.finrank ℚ 𝔲) _ (F'.image fun p => aux_sym_192 i.1.1.1 i.1.1.2 (q p)) (Nat.one_le_pow _ _ (by omega))
    (Finset.forall_mem_image.2 fun p m => ⟨aux_sym_4065 p m, fun P o => (f1 i P o).2 _ ⟨⟨_, aux_lem_14402 hV (aux_sym_2167 p m).1 (aux_sym_1323 p m) (aux_sym_1492 p m), rfl⟩, (aux_sym_9620 p m).2⟩,
      by rw [(mm _ aux_sym_7635 _ aux_sym_4725 _ (aux_sym_1323 p m)).2.2, aux_sym_4257 p m, ← aux_sym_4711 p (aux_sym_4359 hV (aux_sym_2167 p m).1), (aux_sym_2167 p m).2.1], aux_sym_3922 p m⟩) (by
      rwa [Finset.card_image_of_injOn fun p hp p' hp' e => h2 p (u1 hp) p' (u1 hp') (by
        obtain ⟨b, aux_sym_3389, aux_sym_8407⟩ := aux_sym_1492 p hp
        obtain ⟨b', aux_sym_6691, aux_sym_5404⟩ := aux_lem_7253 (aux_sym_1492 p' hp')
        rw [← aux_lem_25809 a aux_sym_7635 i.1.1.2 (aux_sym_1323 p' hp'), ← show _ = aux_sym_192 _ _ (q p') from e, aux_lem_25809 a aux_sym_7635 _ (aux_sym_1323 p hp), aux_sym_8407, smul_smul] at aux_sym_5404
        exact ⟨_, mul_ne_zero aux_sym_6691 aux_sym_3389, aux_sym_5404⟩)])
  obtain ⟨p, m, e0⟩ := Finset.mem_image.1 v2
  have c1 := (tr _ aux_sym_7635 _ aux_sym_4725 V hV).1
  obtain ⟨W, aux_sym_3055, aux_sym_2416, aux_sym_9490, aux_sym_4648, h_step_39768⟩ := ju _ (Z i) x c1 v1 (e0 ▸ (aux_sym_9620 p m).1) (fun t o => by
    have k := f2 i _ (v3 t o)
    have y := aux_mem_lem_668 v1 t o
    obtain ⟨𝓕, aux_sym_2778, y2⟩ := cl _ c1
    obtain ⟨j, h_step_28263⟩ := Function.ne_iff.1 (n0 _ y.2)
    refine ⟨y2.ge ⟨y, fun f hf => ?_⟩, y.1, funext fun n => ?_⟩
    · obtain ⟨n, P, aux_sym_9215, -, rfl⟩ := aux_sym_2778 hf
      exact k P n aux_sym_9215 fun T hT => (y2.le hT.1).2 _ hf
    have aux_sym_9215 := (isHomogeneous_monomial (1 : ℂ) ((Z i).deg n)).sub (isHomogeneous_monomial 1 rfl)
    have h_step_20990 : ∀ z : B.P r, aux_sym_2838 (aux_sym_2832.co M) θ z ∘ (·, j) = θ z.2 j • aux_sym_2832.co M z.1 := fun z => funext fun _ => mul_comm _ _
    have := k _ _ (aux_sym_9215.rename_isHomogeneous (f := (·, j))) fun T hT => by
      rw [eval_rename, h_step_20990, aux_lem_5346 aux_sym_9215, map_sub, ← aux_eq_lem_481, ← aux_eq_lem_481, hT.2.2, sub_self, mul_zero]
    rw [eval_rename, h_step_20990, aux_lem_5346 aux_sym_9215, map_sub, ← aux_eq_lem_481, ← aux_eq_lem_481] at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (pow_ne_zero _ h_step_28263))) aux_sym_5719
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
omit aux_sym_8424 l1 h3

theorem aux_lem_11409 (y₀ : AuxStruct119) (aux_sym_1247 : convexMvpolyDetDef) (aux_sym_1306 : auxDef_11374) (aux_sym_976 : auxDef_5763) : auxDef_8844 := fun am aux_sym_8424 _ l1 aux_sym_2187 aux_sym_1403 aux_sym_10135 al two ju cn => by
  have key : ∀ g, aux_sym_9078.AuxNs1460 fun M => ∀ r 𝔲 (D : aux_sym_2832.AuxNs462 g r M 𝔲), 3 ∣ M → ∀ (B : AuxNs6218 g) (κ : Type) [Fintype κ] (θ : aux_sym_3583 B.D.n ℝ → κ → ℂ) 𝒯,
      B.D.Base M θ 𝒯 → _ ∧ _ := fun g => AuxNs1460.mono (AuxNs1460.aux_decl_400 (AuxNs1460.aux_decl_400 (a.b.fld_134 g) (al g)) (AuxNs1460.aux_decl_400 (AuxNs1460.aux_decl_400 (aux_sym_1403 g) (aux_sym_10135 g)) (ju g)))
      fun M M0 ⟨⟨⟨c₀, 𝒯, hg⟩, al⟩, ⟨aux_sym_1403, aux_sym_10135⟩, ju⟩ r 𝔲 D h3 B κ _ θ h_step_53088 hb => show (∀ V (ε : ℝ), aux_sym_223 (B.X r) (aux_sym_4243 (aux_sym_2838 D.θ θ)) V → 0 < ε →
        ∃ C : ℝ, ∀ s ∈ B.X r, ∀ (k : ℕ) (N : ℝ) (F : Finset (B.P r)), 1 ≤ N → (∀ p ∈ F, p ∈ V ∧ dim (B.X r) (aux_sym_4243 (aux_sym_2838 D.θ θ)) (aux_sym_251 M 𝔲 p) = k ∧
          aux_sym_2832.aux_sym_7288.auxDef_11161 𝔲 N s.1 p.1 ∧ aux_sym_2733 B.E N (B.aux_decl_311 p) (B.aux_decl_311 s)) → (∀ p ∈ F, ∀ q ∈ F, aux_sym_5591 (aux_sym_2838 D.θ θ p) (aux_sym_2838 D.θ θ q) → p = q) →
          C * N ^ ε < F.card → ∃ p ∈ F, AuxNs156 (B.X r) (aux_sym_2838 D.θ θ) (aux_sym_251 M 𝔲) V p) ∧ AuxNs139 (B.X r) (aux_sym_2838 D.θ θ) (aux_sym_251 M 𝔲) (AuxStruct232 M) by
    obtain ⟨c₁, PP, c1, R⟩ := x₀.red B.D
    have c0 := lt_min hg.red.1 c1
    have red : ∀ z ∈ B.X r, ∃ γ, AuxNs3229 γ ∧ ∃ δ ∈ B.D.aux_sym_5807 3, aux_sym_6687 PP (min c₀ c₁) (aux_sym_192 γ δ z) := fun z h =>
      let ⟨γ, u, v⟩ := (a.l.fld_558 g r).2.2.2.2.2.2 _ (fun τ h => (hg.red.2 τ h).imp fun _ => aux_sym_2832.N.aux_lem_17362 c0 (min_le_left _ _)) _ h.1
      let ⟨δ, d, P, m, y, χ, w⟩ := R _ h.2
      ⟨γ, u, δ, d, v, P, m, y, χ, (a.G.f.fld_92 _ Unit _ _ χ c1 w).1 _ c0 (min_le_right _ _)⟩
    have L := (l1 g r B).2
    obtain ⟨-, aux_sym_1323, aux_sym_1492⟩ := aux_sym_10135 r 𝔲 D h3 B κ θ h_step_53088 hb
    have aux_sym_5862 := fun S Q => top (S := S) (Q := Q) a x₀ aux_sym_8424 l1 h3 hg D hb.model.ne M0 (aux_sym_1403 r 𝔲 D h3 B κ θ h_step_53088 hb).2 (fun p h =>
      (al r 𝔲 D h3 B κ θ h_step_53088 hb _ p ((L _ p).1 ((l1 g r B).1 𝔲 D.symm p h).1).1 le_sup_right).2)
      (fun W h => (((aux_sym_1323 ⊤).1 W).1 h).1) aux_sym_1492 (ju r 𝔲 D h3 B κ θ h_step_53088 hb) red
    refine ⟨fun V ε hV hε => ?_, fun V hV ε hε => ?_⟩
    · obtain ⟨E, e, q⟩ := y₀.pd B.D B.D
      obtain ⟨B₂, rfl⟩ := am (g + g) E
      obtain ⟨n, nb⟩ := aux_sym_8017 a l1 D.symm x₀ y₀ aux_sym_8424 two q
      refine (aux_sym_5862 _ _ (aux_lem_27909 a x₀ l1 D.symm q y₀ two (a.b.aux_sym_9596 g r M _ _ hg) hb fun β _ δ ε hε => aux_sym_6121 a x₀ l1 aux_sym_1247 c0 hε aux_sym_1306 aux_sym_976 q M0 h3 hb PP)
        n hV hε).imp fun C h s hs k N F n1 hF => ?_
      obtain ⟨γ₁, i₁, δ₁, d₁, r₁⟩ := red s hs
      refine h ⟨_, r₁⟩ k ⌊N⌋₊ N F n1 (Nat.floor_le (by linarith)) fun p m => ⟨(hF p m).1, (hF p m).2.1, fun z u γ i δ d => ?_⟩
      obtain ⟨v, -, ⟨𝔮, n₁, v1, v2⟩, U, n₂, v3, aux_sym_5719, aux_sym_3314, v6, h_step_35123⟩ := hF p m
      exact (nb _ s hs p (aux_sym_4359 hV v) ⟨𝔮, n₁, Nat.cast_le.2 (Nat.le_floor v1), v2⟩ ⟨U, n₂, v3, aux_sym_5719, aux_sym_3314, Nat.cast_le.2 (Nat.le_floor v6), h_step_35123⟩
        z u γ₁ γ i₁ i δ₁ d₁ δ d).imp fun _ w => ⟨w.1, aux_lem_27392 w.2.1 (Nat.pow_le_pow_right (by omega) n.le_succ), w.2.2⟩
    refine (aux_sym_5862 _ _ (subset_of_complex_lem_9 a l1 D.symm fun β _ δ ε hε => aux_sym_10390 c0 hε aux_sym_1306 cn M0 h3 hb PP) 0 hV hε).imp fun C h k N F n1 hF =>
      h () k N N F (Nat.one_le_cast.2 n1) le_rfl fun p m => ⟨(hF p m).1, (hF p m).2.1, fun z u γ i δ d => ?_⟩
    obtain ⟨v, -, n, v1, l, x, v2, v3, aux_sym_5719⟩ := hF p m
    obtain ⟨aux_sym_7014, aux_sym_619, -⟩ := aux_lem_13670 a l1 D.symm (aux_sym_4359 hV v) u
    rw [aux_sym_251, ← aux_sym_619] at aux_sym_5719
    obtain ⟨γ₀, g1, δ₀, g2, w, aux_sym_8244, aux_sym_10718⟩ := aux_sym_5719.le (aux_mem_lem_2483 ((L _ z).2 ((L _ z).1 ((l1 g r B).1 𝔲 D.symm z aux_sym_7014).1).1).1)
    obtain ⟨aux_sym_3055, aux_sym_2416, -⟩ := ((L _ _).2 ((L _ _).1 v2).1).2.2.1 w aux_sym_8244
    obtain ⟨⟨_, -, -, -, t⟩, _, -, -, -, t'⟩ := And.intro ((aux_sym_8424 g r B).1 γ₀ (aux_sym_2832.aux_sym_9218 a.l g1) δ₀ (aux_sym_10111 x₀.lv _ h3 g2)) ((aux_sym_8424 g r B).1 γ i δ d)
    obtain ⟨l', -, -, t1, t2⟩ := t l
    obtain ⟨l'', -, -, aux_sym_9222, aux_sym_8421⟩ := t' l'
    obtain ⟨aux_sym_9739, aux_sym_7625, aux_sym_1493, -⟩ := t2 w aux_sym_3055
    rw [← show z = aux_sym_192 γ₀ δ₀ w from aux_sym_10718] at aux_sym_9739 aux_sym_7625 aux_sym_1493
    obtain ⟨-, t8, t9, -⟩ := aux_sym_8421 z aux_sym_9739
    refine ⟨l'', t8 (aux_sym_7625 ((((L _ _).1 v2).2 w).1 aux_sym_8244)), aux_lem_27392 (aux_sym_9222 _ (t1 _ v3)) (by rw [pow_one]; omega), t9.ge.trans ((Set.image_mono
      (aux_sym_347 a x₀ aux_sym_8424 l1 h3 aux_sym_1247 aux_sym_2187 D.symm aux_sym_9739 (aux_sym_1493.ge.trans ?_))).trans (aux_eq_lem_825 aux_sym_8424 l1 D.symm i d aux_sym_7014).2.1.le)⟩
    rintro _ ⟨o, aux_sym_9003, rfl⟩
    exact aux_sym_5719.ge ⟨γ₀, g1, δ₀, g2, o, aux_sym_2416.le aux_sym_9003, rfl⟩
  exact ⟨fun g => AuxNs1460.mono (key g) fun M _ h r 𝔲 D h3 B κ _ θ 𝒯 hb => (h r 𝔲 D h3 B κ θ 𝒯 hb).1,
    fun g => AuxNs1460.mono (key g) fun M _ h r 𝔲 D h3 B κ _ θ 𝒯 hb => (h r 𝔲 D h3 B κ θ 𝒯 hb).2⟩

end AuxNs1671.J
