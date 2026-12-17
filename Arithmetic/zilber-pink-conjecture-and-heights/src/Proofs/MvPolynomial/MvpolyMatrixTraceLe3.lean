import Proofs.Derivation.DerivationMvpolyMatrix90
import Proofs.MvPolynomial.MvpolyMatrixRingHom42

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace aux_sym_4729.C.AuxNs5027
open Matrix MvPolynomial aux_sym_6671 aux_sym_6671.aux_sym_7961 aux_sym_6671.aux_sym_7961.P aux_sym_4729.K aux_sym_4729.AuxNs924 aux_sym_4729.K.P
open aux_sym_4702 (aux_sym_6157 AuxNs895 aux_sym_4014)
open AuxNs6498 (AuxNs38 aux_decl_38)
open M (aux_sym_6799 aux_sym_67 complexDef_498 aux_sym_5458 AuxStruct27 auxDef_4192 complexDef_352)
variable {F : ℕ → ℕ} (g : AuxStruct114 F) (r1 : complexDef_498 F) {T : aux_sym_6157} {m : T.aux_sym_6412} {R n : ℕ} {ξ : T.X} {ε : T.F →+* ℂ}
include g in
theorem aux_sym_3161 (k : ℕ) (l : k ≤ 9 := by omega) (x : ℕ) : A k x ≤ F x := aux_sym_4136 g (n := 1) l x
theorem aux_lem_16066 (h : AuxStruct27 ξ) {a : AuxStruct245 m n} (e : ∃ x, a.AuxStruct101 x) : a.AuxStruct101 ξ := fun z => e.elim fun x u => u (by
  rw [h (z.trans (map_zero _).symm), map_zero])
variable (ms : M.aux_sym_7035 m R) (p : aux_sym_11009 ξ ε) {a : AuxStruct245 m n}
include r1 p
theorem complex_lem_376 (i : a.AuxStruct101 ξ) {f : T.F} {Φ : T.R} {e k : ℕ} (l : e ≤ F R) (q : T.φ f * T.ι (m.z (a.I 0) * m.J a.I) ^ e = T.ι Φ)
    (l' : 20 ≤ k := by omega) : (aux_sym_9152 ℂ ((aux_sym_6872 g ms.1.1).aux_sym_326 k) (aux_sym_6799 m ξ) (T.ev ξ Φ) → aux_sym_9152 ℂ ((aux_sym_6872 g ms.1.1).aux_sym_326 (k + 1)) (aux_sym_6799 m ξ) (ε f)) ∧
      (aux_sym_9152 ℂ ((aux_sym_6872 g ms.1.1).aux_sym_326 k) (aux_sym_6799 m ξ) (ε f) → aux_sym_9152 ℂ ((aux_sym_6872 g ms.1.1).aux_sym_326 (k + 1)) (aux_sym_6799 m ξ) (T.ev ξ Φ)) := by
  have : aux_sym_2733 (aux_sym_6872 g ms.1.1) (Fintype.card m.κ) 0 := ⟨ms.1.2.1⟩
  have : aux_sym_2733 (aux_sym_6872 g ms.1.1) e 1 := ⟨l⟩
  have u : ∀ {x}, aux_sym_5458 m R x → aux_sym_9152 ℂ ((aux_sym_6872 g ms.1.1).aux_sym_326 k) (aux_sym_6799 m ξ) (T.ev ξ x) := fun h =>
    complex_lem_80 (i := 1) (complex_lem_202 (complex_lem_70 ms.1 h ξ) (aux_sym_3161 g 1 (by omega) R))
  have : aux_sym_2733 (aux_sym_6872 g ms.1.1) (aux_decl_368 ℂ (m.κ → ℂ)) 1 := ⟨aux_sym_5 _ _ _⟩
  have o := aux_sym_7136 p q
  have i' : T.ev ξ (m.z (a.I 0) * m.J a.I) ≠ 0 := i
  rw [map_mul] at o i'
  exact aux_sym_3308 (s := aux_sym_6872 g ms.1.1) r1 o i' (u (aux_lem_21590 ms.1 (a.I 0))) (u (ms.2 a.I)) l'
theorem complex_le_of_ring_hom_subring_lem (kl : auxDef_12215) (aux_sym_3555 : auxDef_2796 F) {D : AuxStruct54} {K : aux_sym_2962.AuxStruct76 D} {μ : aux_sym_601 K} {ψ : T.F →+* μ.M} {c : aux_sym_7961.AuxNs165 μ n} (i : a.AuxStruct101 ξ) {N : ℕ} (l : N ≤ R)
    (γ : ∀ w b w' b', w.length ≤ 3 → w'.length ≤ 3 → ∃ f, ψ f = aux_decl_156 c w b w' b' ∧ aux_sym_9152 ℂ ((aux_sym_6872 g ms.1.1).aux_sym_326 30) (aux_sym_6799 m ξ) (ε f))
    {L : Subring T.F} {P : aux_sym_6279 L N n} {w : Fin N → List (Fin n)} {b : Fin N → Fin n} (ok : P.AuxNs149) (hs : a.AuxNs346 P)
    (re : Real c P (ψ.comp L.subtype) (of fun i => c.row (w i) (b i))) (bs : ∀ i, (w i).length ≤ 2 ∧ P.aux_sym_3864 (w i) (b i) = Pi.single i 1) :
    (∀ u e i, u.length ≤ 3 → aux_sym_9152 ℂ ((aux_sym_6872 g ms.1.1).aux_sym_326 32) (aux_sym_6799 m ξ) (ε (P.aux_sym_3864 u e i))) ∧
      (∀ i j k, aux_sym_9152 ℂ ((aux_sym_6872 g ms.1.1).aux_sym_326 32) (aux_sym_6799 m ξ) (ε (P.Γ i j k))) ∧ ∀ j i k, aux_sym_9152 ℂ ((aux_sym_6872 g ms.1.1).aux_sym_326 37) (aux_sym_6799 m ξ) (ε (P.c j i k)) := by
  have : aux_sym_2733 (aux_sym_6872 g ms.1.1) (Fintype.card m.κ) 0 := ⟨ms.1.2.1⟩
  have : aux_sym_2733 (aux_sym_6872 g ms.1.1) (aux_decl_368 ℂ (m.κ → ℂ)) 1 := ⟨aux_sym_5 _ _ _⟩
  have : aux_sym_2733 (aux_sym_6872 g ms.1.1) N 0 := ⟨l⟩
  have : aux_sym_2733 (aux_sym_6872 g ms.1.1) n 0 := ⟨a.hn.trans_le ms.1.2.2.2.1⟩
  have := AuxNs366.aux_lem_10622.aux_sym_6872 g ms.1.1
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := kl D K μ n c N L P _ _ re
  have aux_sym_2187 := fun i => (bs i).1.trans (Nat.le_succ 2)
  choose γ h1 h2 using fun u e (h : List.length u ≤ 3) j => γ u e (w j) (b j) h (aux_sym_2187 j)
  have y : (of fun i j => γ (w i) (b i) (aux_sym_2187 i) j) * (of fun i j => ((P.c i * P.c j).trace : T.F)) = 1 :=
    Matrix.map_injective ψ.injective (by
      show Matrix.map _ ψ = Matrix.map _ ψ
      rw [Matrix.map_mul, Matrix.map_one _ (map_zero ψ) (map_one ψ), ← aux_sym_5336]
      exact congrArg (· * _) (Matrix.ext fun i j => (h1 _ _ _ _).trans (aux_lem_5700 c w w b b i j).symm))
  have y' := congrArg (Matrix.map · ε) y
  simp only [Matrix.map_mul, Matrix.map_one _ (map_zero ε) (map_one ε)] at y'
  have hj : ∀ u e i, u.length ≤ 3 → aux_sym_9152 ℂ ((aux_sym_6872 g ms.1.1).aux_sym_326 32) (aux_sym_6799 m ξ) (ε (P.aux_sym_3864 u e i)) := fun u e i h =>
    aux_sym_3958 (s := aux_sym_6872 g ms.1.1) r1 (aux_sym_3161 g 2) (r := fun i => ε (P.aux_sym_3864 u e i)) (v := fun j => ε (γ u e h j)) (funext fun j => by
      have : ∑ i, (P.aux_sym_3864 u e i : T.F) * γ (w i) (b i) (aux_sym_2187 i) j = γ u e h j := ψ.injective (by
        rw [h1, aux_decl_156, ← eq_of_ring_hom_list_lem_2 re, ← dotProduct_mulVec]
        simp only [map_sum, map_mul, h1]
        rfl)
      rw [← this]
      simp only [map_sum, map_mul]
      rfl) y' (fun i j => h2 _ _ _ _) (fun j => h2 _ _ _ _) i
  refine ⟨hj, aux_sym_2134 (s := aux_sym_6872 g ms.1.1) r1 ok (ε.comp L.subtype) bs (fun k j x h => ?_) hj fun b j k =>
    (ψ.injective.comp Subtype.val_injective) (aux_sym_5555 b j k)⟩
  rw [Sc.aux_decl_289, RingHom.comp_apply, Subring.subtype_apply, (hs j).2]
  exact aux_sym_3555 T m _ (aux_lem_8788 ms.1 ((aux_sym_6872 g ms.1.1).up (i := 0))) ξ ε p n a j x i h
omit p
include g
theorem aux_lem_30336 (fr : auxDef_9268) (gb : listDef_85) (kl : auxDef_12215) (no : auxDef_4192 F) (en : complexDef_352 F) (aux_sym_3555 : auxDef_2796 F) (aux_sym_8905 : auxDef_3024 F) (aux_sym_7167 : auxDef_1719 F) : auxDef_579 (aux_sym_8270 F) :=
    fun T D o C m is R s E₀ K μ ψ a c aux_sym_10448 aux_sym_3597 aux_sym_3262 ex hc hr l H ν 𝒬 sh w b hw Q hQ e => by
  have ms := aux_sym_10448.2.1
  obtain ⟨f, ⟨e', he, Φ, fx, -, dg, q⟩, hf⟩ := aux_sym_8905.2 T D o C m is R s E₀ K μ ψ a c aux_sym_10448 aux_sym_3597 aux_sym_3262 ex hc hr l H ν 𝒬 sh w b hw Q hQ e
  refine ⟨f, ⟨e', he.trans ((aux_sym_6872 g ms.1.1).up (i := 1) (j := 99)), Φ, fx, ?_, dg, q⟩, hf⟩
  obtain ⟨ξ, aux_sym_10007⟩ := (no T m R ms.1).2.1
  obtain ⟨ε, p⟩ := aux_decl_187 aux_sym_10007
  have i := aux_lem_16066 aux_sym_10007 ex
  have r := hr ξ i
  have up := fun k => aux_lem_8788 ms.1 ((aux_sym_6872 g ms.1.1).up (i := 0) (j := k))
  have γ : ∀ w b w' b', w.length ≤ 3 → w'.length ≤ 3 → ∃ f, ψ f = aux_decl_156 c w b w' b' ∧ aux_sym_9152 ℂ ((aux_sym_6872 g ms.1.1).aux_sym_326 30) (aux_sym_6799 m ξ) (ε f) :=
    fun w b w' b' h h' => by
      obtain ⟨f, h, e, he, Φ, -, sp, -, q⟩ := aux_sym_7167 T D o C m is R s E₀ K μ ψ a c aux_sym_10448 aux_sym_3597 aux_sym_3262 ex hc hr w b w' b' h h'
      exact ⟨f, h, (complex_lem_376 g r1 ms p i he q).1 (complex_lem_80 (i := 2) (complex_lem_202 (complex_lem_70 (up 1) sp ξ) (aux_sym_3161 g 1 (by omega) _)))⟩
  obtain ⟨P, w₀, b₀, ok, hs, re, -, bs⟩ := gb T D o m K μ ψ _ a c ξ (subringSubgroupDef_2 T m.Γ ξ) aux_sym_3262 hc hr i (fun _ => Iff.rfl) s E₀ aux_sym_3597
  have cs := (complex_le_of_ring_hom_subring_lem g r1 ms p kl aux_sym_3555 i sh.sz.1.1 γ ok hs re fun i => ⟨(bs i).1, (bs i).2.1⟩).2.2
  have aux_sym_2124 := fun f => (aux_sym_3262.val ξ f _).1 (p.2 f)
  obtain ⟨-, ⟨g₀, k, mk, gi, aux_sym_3824⟩, -⟩ := fr D s l H ν 𝒬 E₀ sh.toAuxStruct242 aux_sym_3597 K μ c _ P _ _ _ (ε.comp (Subring.subtype _)) ok re r fun f => aux_sym_2124 f
  obtain ⟨⟨c₀, aux_sym_1850⟩, ⟨𝒟, aux_sym_4725⟩, -⟩ := sh.inv
  replace aux_sym_1850 := fun g => (aux_sym_1850 ℂ ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 c₀.factorial_ne_zero)⟩ g).1
  have ev : ∀ (w : Fin s.N → List (Fin s.m)) (b : Fin s.N → Fin s.m), AuxNs3395 μ (o.pr ξ) (of fun i => c.row (w i) (b i))
    ((of fun i => c.row (w i) (b i)).map (μ.val (o.pr ξ))) := fun w b i j => ⟨aux_sym_7001 r _ _ _, rfl⟩
  have aux_sym_6527 : AuxNs3395 μ (o.pr ξ) (aux_sym_9261 D.L μ.M)⁻¹ (aux_sym_9261 D.L ℂ)⁻¹ := by
    rw [show aux_sym_9261 D.L μ.M = (aux_sym_9261 D.L ℂ).map (algebraMap ℂ μ.M) from Matrix.ext fun _ _ => (map_intCast (algebraMap ℂ μ.M) _).symm, aux_lem_25977]
    exact .const r.1 _
  have aux_sym_4369 : AuxNs3395 μ (o.pr ξ) (of fun i => c.row (w i) (b i))ᵀ ((of fun i => c.row (w i) (b i)).map (μ.val (o.pr ξ)))ᵀ := fun i j => ev w b j i
  have e1 := coeff_eq_of_mvpoly_lem_77 r.1 (((AuxNs3395.const r.1 E₀).mul r.1 aux_sym_6527).mul r.1 aux_sym_4369) Q e
  have e2 := ((ev w₀ b₀).mul r.1 aux_sym_6527).mul r.1 aux_sym_4369
  rw [← hf, (aux_sym_2124 f).2, ← eq_of_ring_hom_lem_52, ← ((aux_sym_1850 k).1 mk).2 Q hQ, ← aux_eq_lem_12757, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← aux_sym_3824, Matrix.mul_assoc g₀,
    Matrix.mul_assoc g₀] at e1
  have : aux_sym_2733 (aux_sym_6872 g ms.1.1) (Fintype.card m.κ) 0 := ⟨ms.1.2.1⟩
  have : aux_sym_2733 (aux_sym_6872 g ms.1.1) (aux_decl_368 ℂ (m.κ → ℂ)) 1 := ⟨aux_sym_5 _ _ _⟩
  have : aux_sym_2733 (aux_sym_6872 g ms.1.1) s.N 0 := ⟨sh.sz.1.1⟩
  have : aux_sym_9112 (aux_sym_6872 g ms.1.1) s.L 0 := ⟨sh.sz.1⟩
  have : aux_sym_2733 (aux_sym_6872 g ms.1.1) e' 1 := ⟨he⟩
  have : aux_sym_2733 (aux_sym_6872 g ms.1.1) T.k 0 := ⟨ms.1.2.2.2.2.1⟩
  have : aux_sym_2733 (aux_sym_6872 g ms.1.1) T.n 0 := ⟨ms.1.2.2.2.1⟩
  have := AuxNs366.aux_lem_10622.aux_sym_6872 g ms.1.1
  have z := val (s := aux_sym_6872 g ms.1.1) (a := aux_sym_6799 m ξ) r1 (aux_sym_3161 g 2) (sh.sz.2.2.2.2 Q hQ) (aux_sym_105 ms.1.1) 𝒟 (fun h u => by
    obtain ⟨δ, d, k, mk, t⟩ := aux_sym_4725 h (sh.aux_sym_8325.1 ▸ u)
    exact ⟨δ, d, k, ((aux_sym_1850 k).1 mk).2 Q hQ, t⟩) gi.1 gi.2.1 (fun j i k => complex_lem_80 (cs j i k)) (fun i j => by
      obtain ⟨f, h, t⟩ := γ (w₀ i) (b₀ i) (w j) (b j) ((bs i).1.trans (Nat.le_succ 2)) ((hw j).trans (Nat.le_succ 2))
      exact (((aux_sym_2124 f).2.symm.trans (congrArg _ (h.trans (aux_lem_5700 c w₀ w b₀ b i j).symm))).trans (e2 i j).2) ▸ complex_lem_80 t) e
  rw [← e1] at z
  have aux_sym_7014 := (en T m _ (up 63) Φ).1 ξ aux_sym_10007 ((complex_lem_376 g r1 ms p i he q).2 z)
  have aux_sym_619 := ((en T m _ (up 64) Φ).2 (by rw [Sc.aux_decl_289]; exact aux_sym_7014)).2.2.1 _ (aux_sym_5 _ _ _) dg fx
  exact aux_lem_11723 aux_sym_619 (((aux_sym_6872 g ms.1.1).aux_decl_289 64).ge.trans ((aux_sym_6872 g ms.1.1).up (j := 99)))
end aux_sym_4729.C.AuxNs5027
