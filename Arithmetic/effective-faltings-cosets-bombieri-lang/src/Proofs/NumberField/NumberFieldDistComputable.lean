module
public import Proofs.NumberField.NumberFieldFinrankLog35

@[expose] public section

namespace AuxNs3019.AuxNs1893

open NumberField aux_sym_5167.V.aux_sym_7037

variable {B B' : ℕ → ℕ} {b b' : ℕ}

theorem AuxNs2490.mono (h : AuxNs2490 b) (hb : b ≤ b') : AuxNs2490 b' :=
  fun M hM => h M (hb.trans hM)

theorem AuxNs5176.mono (h : AuxNs5176 B) (hB : ∀ g, B g ≤ B' g) :
    AuxNs5176 B' :=
  fun r hr f h₁ h₂ h₃ h₄ => h r hr f h₁ h₂ h₃ fun i hi => h₄ i (hi.trans_le (hB r))

theorem AuxNs2961.mono (h : AuxNs2961 B) (hB : ∀ g, B g ≤ B' g) :
    AuxNs2961 B' :=
  fun r hr f h₁ h₂ h₃ => h r hr f h₁ h₂ fun i hi => h₃ i (hi.trans_le (hB r))

theorem AuxNs5601.mono (h : AuxNs5601 B) (hB : ∀ g, B g ≤ B' g) : AuxNs5601 B' :=
  fun r hr f h₁ h₂ h₃ => h r hr f h₁ h₂ fun i hi => h₃ i (hi.trans_le (hB r))

theorem AuxNs1816.mono (h : AuxNs1816 B) (hB : ∀ g, B g ≤ B' g) :
    AuxNs1816 B' :=
  fun r f h₁ h₂ h₃ => h r f h₁ h₂ fun i hi => h₃ i (hi.trans_le (hB r))

theorem AuxNs1234.mono (h : AuxNs1234 b) (hb : b ≤ b') :
    AuxNs1234 b' :=
  fun g h₁ h₂ a c hc h₃ => h g h₁ h₂ a c hc fun i hi => h₃ i (hi.trans_le hb)

section Field

variable {F : Type} [Field F] [NumberField F] {g : ℕ}

theorem AuxNs6455.mono (h : AuxNs6455 F g b) (hb : b ≤ b') : AuxNs6455 F g b' :=
  fun d f α β h₁ h₂ h₃ h₄ h₅ h₆ n hn => h d f α β h₁ h₂ h₃ h₄ h₅ h₆ n (hb.trans hn)

theorem AuxNs3777.mono (h : AuxNs3777 F g b) (hb : b ≤ b') :
    AuxNs3777 F g b' :=
  fun d f α β h₁ h₂ h₃ h₄ h₅ h₆ n hn => h d f α β h₁ h₂ h₃ h₄ h₅ h₆ n (hb.trans hn)

theorem AuxNs4182.mono (h : AuxNs4182 F B) (hB : ∀ g, B g ≤ B' g) :
    AuxNs4182 F B' := fun g hg => (h g hg).mono (hB g)

theorem AuxNs5677.mono (h : AuxNs5677 F B)
    (hB : ∀ g, B g ≤ B' g) : AuxNs5677 F B' := fun g hg => (h g hg).mono (hB g)

end Field

theorem AuxNs701.mono (h : AuxNs701 B)
    (hB : ∀ g, B g ≤ B' g) : AuxNs701 B' :=
  fun g F _ _ hF => ⟨(h g F hF).1.mono (hB g), (h g F hF).2.mono (hB g)⟩

theorem AuxNs5248.mono (h : AuxNs5248 B)
    (hB : ∀ g, B g ≤ B' g) : AuxNs5248 B' :=
  fun g f α h₁ h₂ h₃ h₄ n hn => h g f α h₁ h₂ h₃ h₄ n ((hB g).trans hn)

theorem AuxNs1615.mono {α : Type} [PseudoMetricSpace α] {n : ℕ} {T : Set α} {p : Fin n → α}
    (h : AuxNs1615 b T p) (hb : b ≤ b') : AuxNs1615 b' T p :=
  fun z hz i => (h z hz i).mono hb

theorem AuxNs2116.mono (h : AuxNs2116 B) (hB : ∀ g, B g ≤ B' g) : AuxNs2116 B' :=
  fun g S hS a b c hab u w h₁ h₂ h₃ h₄ => (h g S hS a b c hab u w h₁ h₂ h₃ h₄).mono (hB g)

theorem AuxNs1776.mono (h : AuxNs1776 B) (hB : ∀ g, B g ≤ B' g) :
    AuxNs1776 B' :=
  fun g S hS c r hr u w h₁ h₂ h₃ h₄ => (h g S hS c r hr u w h₁ h₂ h₃ h₄).mono (hB g)

theorem AuxNs2573.mono (h : AuxNs2573 B) (hB : ∀ g, B g ≤ B' g) :
    AuxNs2573 B' :=
  fun g S p hp => (h g S p hp).imp (·.mono (hB g))
    fun ⟨Γ, h₁, h₂, h₃⟩ => ⟨Γ, h₁, h₂, h₃.mono (hB g)⟩

theorem AuxNs5266.mono (h : AuxNs5266 B) (hB : ∀ g, B g ≤ B' g) :
    AuxNs5266 B' := fun g S p hp => (h g S p hp).imp_right (·.mono (hB g))

theorem AuxNs5214.mono (h : AuxNs5214 B) (hB : ∀ g, B g ≤ B' g) :
    AuxNs5214 B' :=
  fun g S p hp => (h g S p hp).imp (fun ⟨Γ, h₁, h₂, h₃⟩ => ⟨Γ, h₁, h₂, h₃.mono (hB g)⟩)
    (·.mono (hB g))

theorem AuxNs3415.mono (h : AuxNs3415 B) (hB : ∀ g, B g ≤ B' g) :
    AuxNs3415 B' :=
  fun g S p hp => (h g S p hp).imp_right (·.trans (by exact_mod_cast hB g))

theorem AuxNs5092.mono (h : AuxNs5092 B) (hB : ∀ g, B g ≤ B' g) :
    AuxNs5092 B' :=
  fun g S p hp => (h g S p hp).imp fun _ hP => ⟨hP.1, hP.2.1.trans (hB g), hP.2.2⟩

theorem AuxNs4697.mono (h : AuxNs4697 B) (hB : ∀ g, B g ≤ B' g) :
    AuxNs4697 B' := by
  intro g S p hp x ρ hρ
  obtain ⟨y, hy⟩ := h g S p hp x ρ hρ
  refine ⟨y, (Metric.ball_subset_ball ?_).trans hy⟩
  gcongr
  exact hB g

theorem AuxNs2494.mono (h : AuxNs2494 B) (hB : ∀ g, B g ≤ B' g) :
    AuxNs2494 B' :=
  fun g P h₁ h₂ x y h₃ => aux_lem_7501 (h g P h₁ h₂ x y h₃) (hB g)

theorem AuxNs5135.mono (h : AuxNs5135 B) (hB : ∀ g, B g ≤ B' g) :
    AuxNs5135 B' :=
  fun g P h₁ h₂ h₃ x y h₄ => aux_lem_7501 (h g P h₁ h₂ h₃ x y h₄) (hB g)

theorem AuxNs6078.mono (h : AuxNs6078 b) (hb : b ≤ b') :
    AuxNs6078 b' :=
  fun x y h₁ h₂ h₃ h₄ => aux_lem_7501 (h x y h₁ h₂ h₃ h₄) hb

theorem computable_lem_136 {K : ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun p : ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2) :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2.2 :=
  (hK.comp (Computable.fst.pair ((Computable.fst.comp Computable.snd).pair
    (Computable.snd.comp (Computable.snd.comp Computable.snd))))).of_eq fun _ => rfl

theorem computable_lem_132 {A : ℕ → ℕ → ℕ → ℕ → ℕ} {K : ℕ → ℕ → ℕ → ℕ}
    (hA : Computable fun p : ℕ × ℕ × ℕ × ℕ => A p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hK : Computable fun p : ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2) :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => A p.1 p.2.1 p.2.2.1 p.2.2.2 + K p.1 p.2.1 p.2.2.2 :=
  Primrec.nat_add.to_comp.comp hA (computable_lem_136 hK)

theorem computable_lem_649 {C : ℕ → ℕ → ℕ} (hB : Computable B) (hC : Computable₂ C) :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => B p.1 + C p.1 p.2.2.1 :=
  Primrec.nat_add.to_comp.comp (hB.comp Computable.fst)
    (hC.comp Computable.fst (Computable.fst.comp (Computable.snd.comp Computable.snd)))

end AuxNs3019.AuxNs1893
